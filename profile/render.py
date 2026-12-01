#!/usr/bin/env python3
"""
GitHub Profile README Card Generator
Generates animated, GitHub-sandbox-safe SVG cards into profile/cards/.
- No JavaScript: inline <style> CSS keyframes + SMIL only
- Subsetted WOFF fonts (Bricolage Grotesque 500/700/800 + Fragment Mono) embedded as base64
- Exact text width measurements from font hmtx tables
- Brand icons from profile/icons.json (simple-icons)
- Supports STATIC=1 for final-frame static rendering and prefers-reduced-motion
"""

from __future__ import annotations

import base64
import colorsys
import datetime as dt
import hashlib
import html
import io
import json
import math
import os
import random
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

from fontTools.subset import Options as SubsetOptions, Subsetter
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw

# ---------------------------------------------------------------------------
# Paths & Palette
# ---------------------------------------------------------------------------

ROOT = Path(__file__).resolve().parent.parent
PROFILE_DIR = ROOT / "profile"
FONTS_DIR = PROFILE_DIR / "fonts"
CARDS_DIR = PROFILE_DIR / "cards"
CONFIG_PATH = PROFILE_DIR / "config.json"
ICONS_PATH = PROFILE_DIR / "icons.json"

BG = "#0F1012"
SURFACE = "#16181C"
BORDER = "#26292E"
RADIUS = 18
TEXT = "#F3EEE6"
MUTED = "#A29C94"

TANGERINE = "#FF8A3D"
BUTTER = "#FFD45C"
SAGE = "#8FD694"
BLUSH = "#FF9EB1"

HEAT = ["#1C1E22", "#2E4429", "#4C7A38", "#8FD694", "#FFD45C", "#FF8A3D"]
ACCENTS = [TANGERINE, BUTTER, SAGE, BLUSH]

STATIC = os.environ.get("STATIC", "0").strip() == "1"


# ---------------------------------------------------------------------------
# Utility Helpers
# ---------------------------------------------------------------------------

def esc(val: Any) -> str:
    """XML-escape text and attribute strings (including every &)."""
    return html.escape(str(val), quote=True)


def clamp(v: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, v))


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(r: int, g: int, b: int) -> str:
    return f"#{int(clamp(r, 0, 255)):02X}{int(clamp(g, 0, 255)):02X}{int(clamp(b, 0, 255)):02X}"


def rel_luminance(hex_color: str) -> float:
    r, g, b = [c / 255.0 for c in hex_to_rgb(hex_color)]
    def lin(c: float) -> float:
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b)


def shade_hex(hex_color: str, factor: float) -> str:
    """Adjust brightness: factor < 0 darkens, factor > 0 lightens."""
    r, g, b = hex_to_rgb(hex_color)
    if factor < 0:
        k = 1.0 + factor
        return rgb_to_hex(r * k, g * k, b * k)
    return rgb_to_hex(r + (255 - r) * factor, g + (255 - g) * factor, b + (255 - b) * factor)


def mix_hex(a: str, b: str, t: float) -> str:
    ra, ga, ba = hex_to_rgb(a)
    rb, gb, bb = hex_to_rgb(b)
    return rgb_to_hex(ra + (rb - ra) * t, ga + (gb - ga) * t, ba + (bb - ba) * t)


def adapt_for_cream(hex_color: str) -> str:
    """Darken very light brand colours so icons read crisply on cream 3D balls."""
    lum = rel_luminance(hex_color)
    if lum <= 0.44:
        return hex_color
    r, g, b = [c / 255.0 for c in hex_to_rgb(hex_color)]
    h, l, s = colorsys.rgb_to_hls(r, g, b)
    # Near-neutral whites/light greys become charcoal ink
    if s < 0.12:
        return "#1E2025"
    target_l = min(l, 0.34)
    nr, ng, nb = colorsys.hls_to_rgb(h, target_l, min(1.0, s * 1.1))
    return rgb_to_hex(nr * 255, ng * 255, nb * 255)


def adapt_for_dark(hex_color: str) -> str:
    """Lighten near-black brand colours so icons stay crisp on #0F1012."""
    if rel_luminance(hex_color) < 0.08:
        return TEXT
    return hex_color


def fmt_num(n: int) -> str:
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 10_000:
        return f"{n / 1_000:.1f}k"
    return f"{n:,}"


def heat_color(count: int, max_count: int) -> str:
    if count <= 0:
        return HEAT[0]
    if max_count <= 1:
        return HEAT[3]
    ratio = math.log1p(count) / math.log1p(max_count)
    idx = int(clamp(math.ceil(ratio * 5), 1, 5))
    return HEAT[idx]


# ---------------------------------------------------------------------------
# Font Measurement & Per-Card WOFF Subsetting (fontTools)
# ---------------------------------------------------------------------------

FONT_SPECS = {
    ("bricolage", 500): ("Bricolage Grotesque", 500, FONTS_DIR / "bricolage-grotesque-latin-500-normal.woff"),
    ("bricolage", 700): ("Bricolage Grotesque", 700, FONTS_DIR / "bricolage-grotesque-latin-700-normal.woff"),
    ("bricolage", 800): ("Bricolage Grotesque", 800, FONTS_DIR / "bricolage-grotesque-latin-800-normal.woff"),
    ("mono", 400): ("Fragment Mono", 400, FONTS_DIR / "fragment-mono-latin-400-normal.woff"),
}


class FontEngine:
    def __init__(self) -> None:
        self.meta: dict[tuple[str, int], dict[str, Any]] = {}
        for key, (css_name, weight, path) in FONT_SPECS.items():
            tt = TTFont(path)
            upm = tt["head"].unitsPerEm
            cmap = tt.getBestCmap() or {}
            hmtx = tt["hmtx"].metrics
            space_adv = hmtx.get(cmap.get(32, "space"), (upm * 0.5, 0))[0]
            self.meta[key] = {
                "css_name": css_name,
                "weight": weight,
                "path": path,
                "upm": upm,
                "cmap": cmap,
                "hmtx": hmtx,
                "space_adv": space_adv,
            }

    def measure(self, text: str, family: str, weight: int, size: float) -> float:
        m = self.meta[(family, weight)]
        cmap = m["cmap"]
        hmtx = m["hmtx"]
        upm = m["upm"]
        fallback = m["space_adv"]
        total = 0.0
        for ch in text:
            g = cmap.get(ord(ch))
            if g and g in hmtx:
                total += hmtx[g][0]
            else:
                total += fallback
        return (total / upm) * size

    def truncate(self, text: str, family: str, weight: int, size: float, max_w: float) -> str:
        if self.measure(text, family, weight, size) <= max_w:
            return text
        ell = "..."
        out = text
        while out and self.measure(out + ell, family, weight, size) > max_w:
            out = out[:-1]
        return (out.rstrip() + ell) if out else ell

    def wrap(self, text: str, family: str, weight: int, size: float, max_w: float, max_lines: int = 2) -> list[str]:
        words = text.split()
        if not words:
            return [""]
        lines: list[str] = []
        cur = words[0]
        for w in words[1:]:
            cand = f"{cur} {w}"
            if self.measure(cand, family, weight, size) <= max_w:
                cur = cand
            else:
                lines.append(cur)
                cur = w
                if len(lines) == max_lines - 1:
                    break
        # append remaining words if we exited early
        used = sum(len(l.split()) for l in lines)
        rem = " ".join(words[used:])
        if rem:
            lines.append(self.truncate(rem, family, weight, size, max_w))
        elif cur and len(lines) < max_lines:
            lines.append(self.truncate(cur, family, weight, size, max_w))
        return lines[:max_lines]


class CardFonts:
    """Tracks exact characters used in a single SVG card and subsets WOFF fonts."""
    def __init__(self, engine: FontEngine) -> None:
        self.engine = engine
        self.chars: dict[tuple[str, int], set[str]] = {}

    def use(self, text: str, family: str, weight: int) -> str:
        bucket = self.chars.setdefault((family, weight), set(" "))
        bucket.update(str(text))
        return str(text)

    def measure(self, text: str, family: str, weight: int, size: float) -> float:
        self.use(text, family, weight)
        return self.engine.measure(text, family, weight, size)

    def font_face_css(self) -> str:
        rules: list[str] = []
        for (family, weight), chars in sorted(self.chars.items()):
            spec = self.engine.meta[(family, weight)]
            tt = TTFont(spec["path"])
            opts = SubsetOptions()
            opts.flavor = "woff"
            opts.layout_features = ["kern", "liga", "calt"]
            subsetter = Subsetter(options=opts)
            subsetter.populate(text="".join(sorted(chars)))
            subsetter.subset(tt)
            buf = io.BytesIO()
            tt.save(buf)
            b64 = base64.b64encode(buf.getvalue()).decode("ascii")
            rules.append(
                f"@font-face {{\n"
                f"  font-family: '{spec['css_name']}';\n"
                f"  font-style: normal;\n"
                f"  font-weight: {weight};\n"
                f"  src: url('data:font/woff;base64,{b64}') format('woff');\n"
                f"}}"
            )
        return "\n".join(rules)


# ---------------------------------------------------------------------------
# SVG Shell & Icon Helpers
# ---------------------------------------------------------------------------

def make_svg(
    w: int,
    h: int,
    fonts: CardFonts,
    css: str,
    defs: str,
    body: str,
    label: str,
    transparent: bool = False,
) -> str:
    font_css = fonts.font_face_css()
    prm_css = (
        "@media (prefers-reduced-motion: reduce) {\n"
        "  *, *::before, *::after {\n"
        "    animation-duration: 0.001ms !important;\n"
        "    animation-iteration-count: 1 !important;\n"
        "    transition-duration: 0.001ms !important;\n"
        "  }\n"
        "  .prm-show { opacity: 1 !important; transform: none !important; clip-path: none !important; }\n"
        "  .prm-hide { opacity: 0 !important; }\n"
        "}\n"
    )
    base_css = (
        ".bric { font-family: 'Bricolage Grotesque', system-ui, -apple-system, sans-serif; }\n"
        ".mono { font-family: 'Fragment Mono', ui-monospace, SFMono-Regular, Menlo, monospace; }\n"
    )
    active_css = "" if STATIC else css
    bg_rect = (
        ""
        if transparent
        else f'<rect x="0.5" y="0.5" width="{w - 1}" height="{h - 1}" rx="{RADIUS}" fill="{BG}" stroke="{BORDER}" stroke-width="1"/>'
    )
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
        f'viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img" aria-label="{esc(label)}">\n'
        f'<style>\n{font_css}\n{base_css}\n{active_css}\n{prm_css}</style>\n'
        f'<defs>\n{defs}\n</defs>\n'
        f'{bg_rect}\n'
        f'{body}\n'
        f'</svg>\n'
    )


def render_icon(
    icons: dict[str, Any],
    slug: str,
    cx: float,
    cy: float,
    size: float,
    fill: str | None = None,
    on_cream: bool = False,
    opacity: float = 1.0,
    adapt: bool | None = None,
) -> str:
    icon = icons.get(slug)
    if not icon:
        return f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{size * 0.4:.2f}" fill="{fill or MUTED}" opacity="{opacity}"/>'
    should_adapt = (fill is None or on_cream) if adapt is None else adapt
    color = fill or icon["hex"]
    if should_adapt:
        color = adapt_for_cream(color) if on_cream else adapt_for_dark(color)
    scale = size / 24.0
    tx = cx - size / 2.0
    ty = cy - size / 2.0
    op_attr = f' opacity="{opacity:.2f}"' if opacity < 0.999 else ""
    return (
        f'<g transform="translate({tx:.2f},{ty:.2f}) scale({scale:.4f})"{op_attr}>'
        f'<path d="{esc(icon["path"])}" fill="{color}"/>'
        f'</g>'
    )


def sample_pill(fonts: CardFonts, x: float, y: float, is_sample: bool) -> str:
    if not is_sample:
        return ""
    txt = fonts.use("SAMPLE DATA", "mono", 400)
    tw = fonts.measure(txt, "mono", 400, 10)
    pw = tw + 16
    return (
        f'<g transform="translate({x - pw:.1f},{y:.1f})">'
        f'<rect width="{pw:.1f}" height="20" rx="6" fill="#1C1E22" stroke="{BORDER}" stroke-width="1"/>'
        f'<text x="{pw / 2:.1f}" y="13.5" text-anchor="middle" class="mono" font-size="10" fill="{MUTED}">{esc(txt)}</text>'
        f'</g>'
    )


# ---------------------------------------------------------------------------
# GitHub GraphQL, Achievements Scraper & Avatar Sampler
# ---------------------------------------------------------------------------

GRAPHQL_QUERY = """
query($login: String!) {
  user(login: $login) {
    name
    avatarUrl(size: 256)
    createdAt
    followers { totalCount }
    repositoriesContributedTo(contributionTypes: [COMMIT, ISSUE, PULL_REQUEST, REPOSITORY]) {
      totalCount
    }
    contributionsCollection {
      totalCommitContributions
      restrictedContributionsCount
      totalPullRequestContributions
      totalIssueContributions
      contributionCalendar {
        totalContributions
        weeks {
          contributionDays {
            date
            contributionCount
            weekday
          }
        }
      }
    }
    allRepos: repositories(ownerAffiliations: OWNER) {
      totalCount
    }
    repositories(first: 100, ownerAffiliations: OWNER, isFork: false, orderBy: {field: STARGAZERS, direction: DESC}) {
      totalCount
      nodes {
        name
        stargazerCount
        languages(first: 8, orderBy: {field: SIZE, direction: DESC}) {
          edges {
            size
            node { name color }
          }
        }
      }
    }
  }
}
"""


def fetch_github_data(username: str, token: str | None) -> dict[str, Any]:
    if not token or not username or username.upper() == "USERNAME":
        return sample_github_data(username)

    req = urllib.request.Request(
        "https://api.github.com/graphql",
        data=json.dumps({"query": GRAPHQL_QUERY, "variables": {"login": username}}).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "User-Agent": "profile-card-renderer",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=18) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        user = (payload.get("data") or {}).get("user")
        if not user:
            print(f"[warn] GraphQL returned no user for '{username}', using sample data.", file=sys.stderr)
            return sample_github_data(username)
    except Exception as exc:
        print(f"[warn] GitHub GraphQL failed ({exc}), using sample data.", file=sys.stderr)
        return sample_github_data(username)

    cc = user["contributionsCollection"]
    cal = cc["contributionCalendar"]
    days: list[dict[str, Any]] = []
    weeks: list[list[dict[str, Any]]] = []
    for w in cal["weeks"]:
        w_days = []
        for d in w["contributionDays"]:
            entry = {"date": d["date"], "count": int(d["contributionCount"]), "weekday": int(d["weekday"])}
            w_days.append(entry)
            days.append(entry)
        weeks.append(w_days)

    stars = 0
    lang_bytes: dict[str, int] = {}
    for repo in user["repositories"]["nodes"]:
        stars += int(repo["stargazerCount"])
        for edge in repo["languages"]["edges"]:
            lname = edge["node"]["name"]
            lang_bytes[lname] = lang_bytes.get(lname, 0) + int(edge["size"])

    created = dt.date.fromisoformat(user["createdAt"][:10])
    years = max(1, round((dt.date.today() - created).days / 365.25, 1))

    return {
        "is_sample": False,
        "name": user.get("name") or username,
        "avatar_url": user.get("avatarUrl") or f"https://avatars.githubusercontent.com/{username}?s=256",
        "followers": int(user["followers"]["totalCount"]),
        "stars": stars,
        "repos": int(user["allRepos"]["totalCount"]),
        "contributed_to": int(user["repositoriesContributedTo"]["totalCount"]),
        "commits": int(cc["totalCommitContributions"]) + int(cc["restrictedContributionsCount"]),
        "prs": int(cc["totalPullRequestContributions"]),
        "issues": int(cc["totalIssueContributions"]),
        "years": years,
        "total_contributions": int(cal["totalContributions"]),
        "weeks": weeks,
        "days": days,
        "languages": lang_bytes,
    }


def sample_github_data(username: str) -> dict[str, Any]:
    """Clearly labelled deterministic sample GitHub dataset for offline / template mode."""
    rng = random.Random(42)
    today = dt.date.today()
    # Align start to Sunday 52 weeks ago (53 weeks total)
    days_since_sun = (today.weekday() + 1) % 7
    start = today - dt.timedelta(days=52 * 7 + days_since_sun)
    weeks: list[list[dict[str, Any]]] = []
    days: list[dict[str, Any]] = []
    cur = start
    for w_idx in range(53):
        w_days = []
        for wd in range(7):
            if cur > today:
                break
            wave = 0.55 + 0.45 * math.sin(w_idx * 0.25)
            is_weekend = wd in (0, 6)
            prob = 0.52 if is_weekend else 0.84
            # Guarantee an active 19-day current streak ending today
            if (today - cur).days < 19:
                count = rng.randint(3, 11)
            elif rng.random() < prob:
                base = rng.randint(1, 9) if not is_weekend else rng.randint(1, 5)
                count = max(1, int(round(base * wave)))
            else:
                count = 0
            # Peak spike around week 38
            if w_idx == 38 and wd == 3:
                count = 24
            entry = {"date": cur.isoformat(), "count": count, "weekday": wd}
            w_days.append(entry)
            days.append(entry)
            cur += dt.timedelta(days=1)
        if w_days:
            weeks.append(w_days)

    total_contrib = sum(d["count"] for d in days)
    return {
        "is_sample": True,
        "name": None,
        "avatar_url": None,
        "followers": 142,
        "stars": 118,
        "repos": 34,
        "contributed_to": 14,
        "commits": 1140,
        "prs": 68,
        "issues": 19,
        "years": 3.4,
        "total_contributions": total_contrib,
        "weeks": weeks,
        "days": days,
        "languages": {
            "TypeScript": 462_000,
            "Python": 358_000,
            "Go": 214_000,
            "Rust": 146_000,
            "CSS": 68_000,
            "Shell": 39_000,
        },
    }


def compute_streaks(days: list[dict[str, Any]]) -> dict[str, Any]:
    if not days:
        return {
            "total": 0, "total_range": "-",
            "current": 0, "current_range": "No active streak",
            "longest": 0, "longest_range": "-",
        }
    total = sum(d["count"] for d in days)
    fmt = lambda s: dt.date.fromisoformat(s).strftime("%b %d, %Y")
    fmt_short = lambda s: dt.date.fromisoformat(s).strftime("%b %d")
    total_range = f"{fmt(days[0]['date'])} - {fmt(days[-1]['date'])}"

    longest = 0
    longest_start = longest_end = days[0]["date"]
    run = 0
    run_start = days[0]["date"]
    for d in days:
        if d["count"] > 0:
            if run == 0:
                run_start = d["date"]
            run += 1
            if run >= longest:
                longest = run
                longest_start = run_start
                longest_end = d["date"]
        else:
            run = 0

    # Current streak: allow today to have 0 if yesterday > 0 (GitHub Streak convention)
    idx = len(days) - 1
    if idx >= 0 and days[idx]["count"] == 0 and idx > 0 and days[idx - 1]["count"] > 0:
        idx -= 1
    cur = 0
    cur_end = days[idx]["date"] if idx >= 0 else ""
    cur_start = cur_end
    while idx >= 0 and days[idx]["count"] > 0:
        cur += 1
        cur_start = days[idx]["date"]
        idx -= 1

    return {
        "total": total,
        "total_range": total_range,
        "current": cur,
        "current_range": f"{fmt_short(cur_start)} - {fmt_short(cur_end)}" if cur > 0 else "Start today!",
        "longest": longest,
        "longest_range": f"{fmt_short(longest_start)} - {fmt_short(longest_end)}" if longest > 0 else "-",
    }


def fetch_achievements(username: str) -> tuple[list[dict[str, Any]], bool]:
    sample = [
        {"slug": "pull-shark", "name": "Pull Shark", "tier": 3},
        {"slug": "quickdraw", "name": "Quickdraw", "tier": 1},
        {"slug": "yolo", "name": "YOLO", "tier": 1},
        {"slug": "pair-extraordinaire", "name": "Pair Extraordinaire", "tier": 2},
        {"slug": "starstruck", "name": "Starstruck", "tier": 2},
        {"slug": "galaxy-brain", "name": "Galaxy Brain", "tier": 1},
    ]
    if not username or username.upper() == "USERNAME":
        return sample, True

    url = f"https://github.com/{username}?tab=achievements"
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; profile-cards/1.0)"})
    try:
        with urllib.request.urlopen(req, timeout=14) as resp:
            page = resp.read().decode("utf-8", errors="ignore")
    except Exception as exc:
        print(f"[warn] Achievements scrape failed ({exc}), using sample data.", file=sys.stderr)
        return sample, True

    # Parse achievement cards from GitHub's HTML
    cards = re.findall(
        r'alt="Achievement:\s*([^"]+)"[^>]*>.*?(?:achievement-tier-label[^>]*>\s*x(\d+)\s*<)?',
        page,
        flags=re.DOTALL | re.IGNORECASE,
    )
    seen: dict[str, int] = {}
    for name, tier in cards:
        clean = html.unescape(name).strip()
        t = int(tier) if tier else 1
        seen[clean] = max(seen.get(clean, 1), t)
    if not seen:
        return sample, True

    out = []
    for name, tier in list(seen.items())[:6]:
        slug = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")
        out.append({"slug": slug, "name": name, "tier": tier})
    return out, False


def build_fallback_avatar() -> Image.Image:
    """Create a rich, warm geometric portrait emblem in Pillow when offline."""
    size = 256
    img = Image.new("RGBA", (size, size), (22, 24, 28, 255))
    draw = ImageDraw.Draw(img)
    # Warm radial-like layered backdrop
    for r, col in [
        (132, (28, 30, 36, 255)),
        (106, (45, 36, 30, 255)),
        (82, (74, 48, 32, 255)),
    ]:
        draw.ellipse((128 - r, 128 - r, 128 + r, 128 + r), fill=col)
    # Sunset halo + geometric developer silhouette
    draw.pieslice((36, 36, 220, 220), 185, 355, fill=(255, 138, 61, 255))
    draw.pieslice((56, 56, 200, 200), 195, 345, fill=(255, 212, 92, 255))
    # Head & shoulders stylized silhouette
    draw.ellipse((94, 72, 162, 140), fill=(243, 238, 230, 255))
    draw.ellipse((80, 146, 176, 248), fill=(143, 214, 148, 255))
    # Glasses / visor accent
    draw.rounded_rectangle((103, 98, 125, 112), radius=4, fill=(15, 16, 18, 255))
    draw.rounded_rectangle((131, 98, 153, 112), radius=4, fill=(15, 16, 18, 255))
    draw.line((125, 104, 131, 104), fill=(255, 138, 61, 255), width=3)
    return img


def load_avatar_and_tiles(avatar_url: str | None, username: str) -> tuple[str, list[dict[str, Any]]]:
    img: Image.Image | None = None
    local_av = os.environ.get("AVATAR_PATH")
    if local_av and Path(local_av).is_file():
        try:
            img = Image.open(local_av).convert("RGBA").resize((256, 256), Image.Resampling.LANCZOS)
        except Exception:
            img = None
    urls = [u for u in [avatar_url, f"https://avatars.githubusercontent.com/{username}?s=256" if username.upper() != "USERNAME" else None] if u]
    if img is None:
        for u in urls:
            try:
                req = urllib.request.Request(u, headers={"User-Agent": "profile-card-renderer"})
                with urllib.request.urlopen(req, timeout=12) as resp:
                    data = resp.read()
                img = Image.open(io.BytesIO(data)).convert("RGBA").resize((256, 256), Image.Resampling.LANCZOS)
                break
            except Exception:
                continue

    if img is None:
        img = build_fallback_avatar()

    # Circular-masked PNG data URI
    mask = Image.new("L", (256, 256), 0)
    ImageDraw.Draw(mask).ellipse((0, 0, 255, 255), fill=255)
    circ = Image.new("RGBA", (256, 256), (0, 0, 0, 0))
    circ.paste(img, (0, 0), mask)
    buf = io.BytesIO()
    circ.save(buf, format="PNG", optimize=True)
    avatar_b64 = "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode("ascii")

    # Sample ~450 colour tiles inside a 24x24 grid within circle r <= 12.0
    grid = 24
    cell = 256.0 / grid
    rng = random.Random(hashlib.md5(username.encode()).hexdigest())
    tiles: list[dict[str, Any]] = []
    for gy in range(grid):
        for gx in range(grid):
            dx_c = (gx + 0.5) - grid / 2.0
            dy_c = (gy + 0.5) - grid / 2.0
            if dx_c * dx_c + dy_c * dy_c > (grid / 2.0) ** 2:
                continue
            x0 = int(gx * cell)
            y0 = int(gy * cell)
            x1 = min(256, int((gx + 1) * cell))
            y1 = min(256, int((gy + 1) * cell))
            crop = img.crop((x0, y0, x1, y1))
            px = list(crop.get_flattened_data() if hasattr(crop, "get_flattened_data") else crop.getdata())
            n = max(1, len(px))
            r = sum(p[0] for p in px) // n
            g = sum(p[1] for p in px) // n
            b = sum(p[2] for p in px) // n
            angle = math.atan2(dy_c, dx_c) + rng.uniform(-0.6, 0.6)
            dist = rng.uniform(55, 165)
            tiles.append({
                "nx": (gx + 0.5) / grid,
                "ny": (gy + 0.5) / grid,
                "color": rgb_to_hex(r, g, b),
                "dx": round(math.cos(angle) * dist, 1),
                "dy": round(math.sin(angle) * dist, 1),
                "rot": round(rng.uniform(-160, 160), 1),
                "delay": round(rng.uniform(0.0, 1.35), 2),
            })
    return avatar_b64, tiles


# ---------------------------------------------------------------------------
# Card 01: Header
# ---------------------------------------------------------------------------

def render_card_01(
    engine: FontEngine,
    icons: dict[str, Any],
    cfg: dict[str, Any],
    gh: dict[str, Any],
    avatar_b64: str,
    tiles: list[dict[str, Any]],
) -> str:
    W, H = 1280, 430
    fonts = CardFonts(engine)
    cx, cy = 228, 196
    av_r = 86

    # Weekly radial bars (52 weeks)
    weeks = gh["weeks"][-52:]
    week_totals = [sum(d["count"] for d in w) for w in weeks]
    while len(week_totals) < 52:
        week_totals.insert(0, 0)
    max_wk = max(1, max(week_totals))

    radial_bars = []
    for i, wt in enumerate(week_totals):
        ang = -math.pi / 2 + (i / 52.0) * 2 * math.pi
        bar_len = 6.0 + (22.0 * (math.log1p(wt) / math.log1p(max_wk))) if wt > 0 else 4.0
        r0 = 107.0
        r1 = r0 + bar_len
        x0, y0 = cx + r0 * math.cos(ang), cy + r0 * math.sin(ang)
        x1, y1 = cx + r1 * math.cos(ang), cy + r1 * math.sin(ang)
        col = heat_color(wt, max_wk)
        radial_bars.append(
            f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x1:.1f}" y2="{y1:.1f}" '
            f'stroke="{col}" stroke-width="3.6" stroke-linecap="round" opacity="0.92"/>'
        )

    # 8 orbiting tech logos on dashed circle r=150
    orbit_r = 150
    orbit_slugs = cfg["orbit_skills"][:8]
    orbit_items = []
    for i, slug in enumerate(orbit_slugs):
        ang = (i / len(orbit_slugs)) * 2 * math.pi - math.pi / 2
        ix = cx + orbit_r * math.cos(ang)
        iy = cy + orbit_r * math.sin(ang)
        counter_rot = (
            ""
            if STATIC
            else f'<animateTransform attributeName="transform" type="rotate" from="0 {ix:.1f} {iy:.1f}" to="-360 {ix:.1f} {iy:.1f}" dur="32s" repeatCount="indefinite"/>'
        )
        orbit_items.append(
            f'<g>\n{counter_rot}'
            f'<circle cx="{ix:.1f}" cy="{iy:.1f}" r="16" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1.2"/>\n'
            f'{render_icon(icons, slug, ix, iy, 17)}\n'
            f'</g>'
        )
    orbit_rot = (
        ""
        if STATIC
        else f'<animateTransform attributeName="transform" type="rotate" from="0 {cx} {cy}" to="360 {cx} {cy}" dur="32s" repeatCount="indefinite"/>'
    )

    # ~450 colour tiles inside avatar circle
    tile_sz = (av_r * 2) / 24.0
    tile_rects = []
    for t in tiles:
        tx = (cx - av_r) + t["nx"] * (av_r * 2) - tile_sz / 2
        ty = (cy - av_r) + t["ny"] * (av_r * 2) - tile_sz / 2
        if STATIC:
            continue
        tile_rects.append(
            f'<rect class="tile" x="{tx:.1f}" y="{ty:.1f}" width="{tile_sz + 0.5:.1f}" height="{tile_sz + 0.5:.1f}" rx="1.4" '
            f'fill="{t["color"]}" style="--dx:{t["dx"]}px;--dy:{t["dy"]}px;--r:{t["rot"]}deg;animation-delay:{t["delay"]}s"/>'
        )

    # Status bubble (centered cleanly below the orbit ring with zero overlap)
    status_txt = fonts.use(cfg.get("status_bubble", "shipping code"), "mono", 400)
    st_w = fonts.measure(status_txt, "mono", 400, 11) + 36
    st_x, st_y = cx - st_w / 2.0, cy + orbit_r + 24

    # Right column
    rx = 446
    max_rw = 790
    cmd_prompt = fonts.use("~/github $ ", "mono", 400)
    cmd_text = fonts.use("whoami", "mono", 400)
    cmd_pw = fonts.measure(cmd_prompt, "mono", 400, 15)

    display_name = cfg.get("name") or gh.get("name") or cfg.get("username", "")
    display_name = fonts.use(display_name, "bricolage", 800)
    name_size = 70.0
    nw = fonts.measure(display_name, "bricolage", 800, name_size)
    if nw > max_rw:
        name_size = max(44.0, 70.0 * max_rw / nw)

    # Typewriter cycling 4 roles (16s total, 4s each)
    roles = [fonts.use(r, "mono", 400) for r in cfg["roles"][:4]]
    role_size = 18.0
    role_elements = []
    role_css_rules = []
    char_w = fonts.measure("M", "mono", 400, role_size)
    if STATIC:
        role0 = roles[0]
        rw0 = fonts.measure(role0, "mono", 400, role_size)
        role_elements.append(
            f'<text x="{rx}" y="198" class="mono" font-size="{role_size}" fill="{BUTTER}">{esc(role0)}</text>'
            f'<rect x="{rx + rw0 + 4:.1f}" y="182" width="11" height="20" rx="2" fill="{TANGERINE}"/>'
        )
    else:
        for idx, rtext in enumerate(roles):
            n_chars = max(1, len(rtext))
            rw = fonts.measure(rtext, "mono", 400, role_size)
            slot_s = idx * 4.0
            # Each role takes 25% of 16s loop
            p0 = idx * 25.0
            p_in = p0 + 1.0
            p_typed = p0 + 10.0
            p_hold = p0 + 21.0
            p_out = p0 + 24.0
            role_css_rules.append(
                f"@keyframes roleClip{idx} {{\n"
                f"  0%, {p0:.1f}% {{ opacity: 0; clip-path: inset(0 {rw + 4:.1f}px 0 0); }}\n"
                f"  {p_in:.1f}% {{ opacity: 1; clip-path: inset(0 {rw + 4:.1f}px 0 0); }}\n"
                f"  {p_typed:.1f}%, {p_hold:.1f}% {{ opacity: 1; clip-path: inset(0 0px 0 0); }}\n"
                f"  {p_out:.1f}%, 100% {{ opacity: 0; clip-path: inset(0 {rw + 4:.1f}px 0 0); }}\n"
                f"}}\n"
                f"@keyframes cursorMove{idx} {{\n"
                f"  0%, {p0:.1f}% {{ opacity: 0; transform: translateX(0px); }}\n"
                f"  {p_in:.1f}% {{ opacity: 1; transform: translateX(0px); }}\n"
                f"  {p_typed:.1f}%, {p_hold:.1f}% {{ opacity: 1; transform: translateX({rw + 4:.1f}px); }}\n"
                f"  {p_out:.1f}%, 100% {{ opacity: 0; transform: translateX(0px); }}\n"
                f"}}\n"
                f".role-{idx} {{ opacity: 0; animation: roleClip{idx} 16s steps({n_chars}, end) infinite; }}\n"
                f".cur-{idx} {{ opacity: 0; animation: cursorMove{idx} 16s steps({n_chars}, end) infinite; }}\n"
            )
            prm_cls = "prm-show" if idx == 0 else "prm-hide"
            role_elements.append(
                f'<text x="{rx}" y="198" class="mono role-{idx} {prm_cls}" font-size="{role_size}" fill="{BUTTER}">{esc(rtext)}</text>'
                f'<rect x="{rx}" y="182" width="11" height="20" rx="2" fill="{TANGERINE}" class="cur-{idx} prm-hide"/>'
            )

    # Meta lines with drawn icons
    loc_txt = fonts.use(cfg["location"], "bricolage", 500)
    col_txt = fonts.use(f"{cfg['college']} ({cfg['college_years']})", "bricolage", 500)
    lrn_txt = fonts.use(f"Learning: {cfg['learning']}", "bricolage", 500)

    # 4 stat tiles
    stats_row = [
        ("Followers", fmt_num(gh["followers"]), TANGERINE),
        ("Total Stars", fmt_num(gh["stars"]), BUTTER),
        ("Repositories", fmt_num(gh["repos"]), SAGE),
        ("Year Contribs", fmt_num(gh["total_contributions"]), BLUSH),
    ]
    stat_cards = []
    sw, sh, sgap = 180, 56, 18
    for i, (lbl, val, col) in enumerate(stats_row):
        sx = rx + i * (sw + sgap)
        sy = 342
        l_u = fonts.use(lbl, "mono", 400)
        v_u = fonts.use(val, "bricolage", 800)
        stat_cards.append(
            f'<g transform="translate({sx},{sy})">'
            f'<rect width="{sw}" height="{sh}" rx="12" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1"/>'
            f'<rect x="0" y="10" width="3" height="{sh - 20}" rx="1.5" fill="{col}"/>'
            f'<text x="16" y="25" class="bric" font-weight="800" font-size="21" fill="{TEXT}">{esc(v_u)}</text>'
            f'<text x="16" y="43" class="mono" font-size="11" fill="{MUTED}">{esc(l_u)}</text>'
            f'</g>'
        )

    spin_ring = (
        ""
        if STATIC
        else f'<animateTransform attributeName="transform" type="rotate" from="0 {cx} {cy}" to="360 {cx} {cy}" dur="8s" repeatCount="indefinite"/>'
    )

    css = (
        "@keyframes tileDance {\n"
        "  0%   { opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }\n"
        "  16%  { opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }\n"
        "  32%  { opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }\n"
        "  42%  { opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }\n"
        "  78%  { opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }\n"
        "  84%  { opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }\n"
        "  98%, 100% { opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }\n"
        "}\n"
        "@keyframes photoFade {\n"
        "  0%, 26% { opacity: 0; }\n"
        "  36%, 76% { opacity: 1; }\n"
        "  84%, 100% { opacity: 0; }\n"
        "}\n"
        "@keyframes scanSweep {\n"
        "  0%, 42% { opacity: 0; transform: translateX(-160px); }\n"
        "  46% { opacity: 0.9; }\n"
        "  56% { opacity: 0.9; transform: translateX(180px); }\n"
        "  60%, 100% { opacity: 0; transform: translateX(180px); }\n"
        "}\n"
        "@keyframes dotPulse {\n"
        "  0%, 100% { opacity: 1; transform: scale(1); }\n"
        "  50% { opacity: 0.45; transform: scale(0.75); }\n"
        "}\n"
        ".tile { transform-box: fill-box; transform-origin: center; animation: tileDance 14s cubic-bezier(.22,.8,.28,1) infinite; }\n"
        ".avatar-real { animation: photoFade 14s ease-in-out infinite; }\n"
        ".scan-bar { animation: scanSweep 14s ease-in-out infinite; }\n"
        ".status-dot { transform-box: fill-box; transform-origin: center; animation: dotPulse 2.2s ease-in-out infinite; }\n"
        + "\n".join(role_css_rules)
    )

    defs = (
        f'<clipPath id="av-clip"><circle cx="{cx}" cy="{cy}" r="{av_r}"/></clipPath>\n'
        f'<linearGradient id="ring-grad" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}"/>'
        f'<stop offset="50%" stop-color="{BUTTER}"/>'
        f'<stop offset="100%" stop-color="{SAGE}"/>'
        f'</linearGradient>\n'
        f'<linearGradient id="scan-grad" x1="0%" y1="0%" x2="100%" y2="0%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'<stop offset="50%" stop-color="#FFF7E2" stop-opacity="0.55"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'</linearGradient>'
    )

    body = (
        # Left assembly
        f'<circle cx="{cx}" cy="{cy}" r="{orbit_r}" fill="none" stroke="{BORDER}" stroke-width="1.2" stroke-dasharray="5 6"/>\n'
        f'<g>\n{orbit_rot}\n' + "\n".join(orbit_items) + '\n</g>\n'
        + "\n".join(radial_bars) + "\n"
        f'<circle cx="{cx}" cy="{cy}" r="97" fill="none" stroke="url(#ring-grad)" stroke-width="4" stroke-linecap="round" stroke-dasharray="490 120">\n'
        f'{spin_ring}\n</circle>\n'
        f'<circle cx="{cx}" cy="{cy}" r="{av_r}" fill="#16181C"/>\n'
        f'<g clip-path="url(#av-clip)">\n'
        + ("\n".join(tile_rects) + "\n" if not STATIC else "")
        + f'<image href="{avatar_b64}" x="{cx - av_r}" y="{cy - av_r}" width="{av_r * 2}" height="{av_r * 2}" class="avatar-real prm-show"/>\n'
        + (f'<g transform="skewX(-18)"><rect x="{cx - 45}" y="{cy - av_r - 10}" width="75" height="{av_r * 2 + 20}" fill="url(#scan-grad)" class="scan-bar prm-hide"/></g>\n' if not STATIC else "")
        + f'</g>\n'
        f'<circle cx="{cx}" cy="{cy}" r="{av_r}" fill="none" stroke="{BORDER}" stroke-width="1.5"/>\n'
        # Status bubble
        f'<g transform="translate({st_x},{st_y})">'
        f'<rect width="{st_w:.1f}" height="28" rx="14" fill="{SURFACE}" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<circle cx="15" cy="14" r="4.2" fill="{SAGE}" class="status-dot"/>'
        f'<text x="26" y="18" class="mono" font-size="11" fill="{TEXT}">{esc(status_txt)}</text>'
        f'</g>\n'
        # Right column
        f'<text x="{rx}" y="76" class="mono" font-size="15">'
        f'<tspan fill="{TANGERINE}">{esc(cmd_prompt)}</tspan>'
        f'<tspan fill="{MUTED}">{esc(cmd_text)}</tspan></text>\n'
        f'<text x="{rx}" y="150" class="bric" font-weight="800" font-size="{name_size:.1f}" fill="{TEXT}">{esc(display_name)}</text>\n'
        + "\n".join(role_elements) + "\n"
        # Meta icon lines
        # Location pin
        f'<g transform="translate({rx}, 228)">'
        f'<path d="M8 1.5C4.96 1.5 2.5 3.96 2.5 7c0 4.2 5.5 9.5 5.5 9.5S13.5 11.2 13.5 7c0-3.04-2.46-5.5-5.5-5.5zm0 7.5a2 2 0 1 1 0-4 2 2 0 0 1 0 4z" fill="{TANGERINE}"/>'
        f'<text x="24" y="13.5" class="bric" font-weight="500" font-size="15" fill="{TEXT}">{esc(loc_txt)}</text>'
        f'</g>\n'
        # Graduation cap
        f'<g transform="translate({rx}, 260)">'
        f'<path d="M8 2L1 5.5 8 9l5.5-2.75V11h1.5V5.5L8 2zm-4.5 5.8v3.1C3.5 12.6 5.5 14 8 14s4.5-1.4 4.5-3.1V7.8L8 10.05 3.5 7.8z" fill="{BUTTER}"/>'
        f'<text x="24" y="13.5" class="bric" font-weight="500" font-size="15" fill="{TEXT}">{esc(col_txt)}</text>'
        f'</g>\n'
        # Spark / Learning icon
        f'<g transform="translate({rx}, 292)">'
        f'<path d="M8 1l1.8 4.4L14.5 7l-4.7 1.6L8 13l-1.8-4.4L1.5 7l4.7-1.6L8 1z" fill="{SAGE}"/>'
        f'<text x="24" y="13.5" class="bric" font-weight="500" font-size="15" fill="{MUTED}">{esc(lrn_txt)}</text>'
        f'</g>\n'
        + "\n".join(stat_cards) + "\n"
        + sample_pill(fonts, W - 24, 24, gh["is_sample"])
    )

    return make_svg(W, H, fonts, css, defs, body, f"{display_name} GitHub Header")


# ---------------------------------------------------------------------------
# Card 02: About as Chat App
# ---------------------------------------------------------------------------

def render_card_02(
    engine: FontEngine,
    cfg: dict[str, Any],
    gh: dict[str, Any],
    avatar_b64: str,
) -> str:
    W = 1280
    fonts = CardFonts(engine)
    display_name = fonts.use(cfg["name"], "bricolage", 700)
    status_str = fonts.use("online • usually replies in a commit", "mono", 400)
    tag_str = fonts.use("~/about.chat", "mono", 400)

    msgs: list[tuple[str, str]] = []
    for pair in cfg["about_chat"][:4]:
        msgs.append(("q", pair["q"]))
        msgs.append(("a", pair["a"]))

    y_cur = 88
    rows_svg: list[str] = []
    css_rules: list[str] = []
    total_dur = 22.0

    for idx, (kind, raw_txt) in enumerate(msgs):
        is_q = kind == "q"
        weight = 500
        font_sz = 14.5
        max_text_w = 560.0
        lines = engine.wrap(raw_txt, "bricolage", weight, font_sz, max_text_w, max_lines=2)
        for ln in lines:
            fonts.use(ln, "bricolage", weight)
        text_w = max(fonts.measure(ln, "bricolage", weight, font_sz) for ln in lines)
        bw = text_w + 38
        bh = 42 if len(lines) == 1 else 62
        bx = 34.0 if is_q else (W - 34.0 - bw)
        fill = "#1C1E22" if is_q else TANGERINE
        stroke = BORDER if is_q else TANGERINE
        ink = TEXT if is_q else BG

        # Timing inside 22s loop: 8 slots across 0..17.6s
        t_start = idx * 2.15
        t_type_end = t_start + 1.05
        t_hold_end = 19.8
        t_fade_end = 21.3

        p0 = (t_start / total_dur) * 100
        p1 = ((t_start + 0.15) / total_dur) * 100
        p2 = (t_type_end / total_dur) * 100
        p3 = ((t_type_end + 0.35) / total_dur) * 100
        p4 = (t_hold_end / total_dur) * 100
        p5 = (t_fade_end / total_dur) * 100

        if not STATIC:
            css_rules.append(
                f"@keyframes typ{idx} {{\n"
                f"  0%, {p0:.2f}% {{ opacity: 0; transform: scale(0.85); }}\n"
                f"  {p1:.2f}%, {p2:.2f}% {{ opacity: 1; transform: scale(1); }}\n"
                f"  {p2 + 0.5:.2f}%, 100% {{ opacity: 0; transform: scale(0.85); }}\n"
                f"}}\n"
                f"@keyframes msg{idx} {{\n"
                f"  0%, {p2:.2f}% {{ opacity: 0; transform: translateY(8px) scale(0.95); }}\n"
                f"  {p3:.2f}%, {p4:.2f}% {{ opacity: 1; transform: translateY(0px) scale(1); }}\n"
                f"  {p5:.2f}%, 100% {{ opacity: 0; transform: translateY(-4px) scale(0.97); }}\n"
                f"}}\n"
                f".typ-{idx} {{ transform-box: fill-box; transform-origin: {'left' if is_q else 'right'} center; opacity: 0; animation: typ{idx} 22s ease-out infinite; }}\n"
                f".msg-{idx} {{ transform-box: fill-box; transform-origin: {'left' if is_q else 'right'} center; opacity: 0; animation: msg{idx} 22s cubic-bezier(.22,.85,.3,1) infinite; }}\n"
            )

        # Typing indicator (3 bouncing dots)
        tx = 34.0 if is_q else (W - 34.0 - 58.0)
        ty = y_cur + (bh - 32) / 2.0
        dot_col = MUTED if is_q else BG
        if not STATIC:
            rows_svg.append(
                f'<g transform="translate({tx:.1f},{ty:.1f})"><g class="typ-{idx} prm-hide">'
                f'<rect width="58" height="32" rx="16" fill="{fill}" stroke="{stroke}" stroke-width="1"/>'
                f'<circle cx="19" cy="16" r="3.2" fill="{dot_col}" class="dot-b1"/>'
                f'<circle cx="29" cy="16" r="3.2" fill="{dot_col}" class="dot-b2"/>'
                f'<circle cx="39" cy="16" r="3.2" fill="{dot_col}" class="dot-b3"/>'
                f'</g></g>'
            )

        # Message bubble
        text_lines = []
        base_ty = 26 if len(lines) == 1 else 25
        for li, ln in enumerate(lines):
            text_lines.append(
                f'<text x="19" y="{base_ty + li * 21}" class="bric" font-weight="500" font-size="{font_sz}" fill="{ink}">{esc(ln)}</text>'
            )
        rows_svg.append(
            f'<g transform="translate({bx:.1f},{y_cur:.1f})"><g class="msg-{idx} prm-show">'
            f'<rect width="{bw:.1f}" height="{bh}" rx="16" fill="{fill}" stroke="{stroke}" stroke-width="1"/>'
            + "".join(text_lines)
            + f'</g></g>'
        )
        y_cur += bh + 12

    H = y_cur + 22
    css = (
        "@keyframes dotBounce {\n"
        "  0%, 60%, 100% { transform: translateY(0px); opacity: 0.45; }\n"
        "  30% { transform: translateY(-4px); opacity: 1; }\n"
        "}\n"
        ".dot-b1 { animation: dotBounce 0.9s ease-in-out infinite; }\n"
        ".dot-b2 { animation: dotBounce 0.9s ease-in-out 0.15s infinite; }\n"
        ".dot-b3 { animation: dotBounce 0.9s ease-in-out 0.30s infinite; }\n"
        + "\n".join(css_rules)
    )

    defs = '<clipPath id="mini-av"><circle cx="46" cy="34" r="18"/></clipPath>'
    body = (
        f'<path d="M 18.5 0.5 H {W - 18.5} A 18 18 0 0 1 {W - 0.5} 18.5 V 68 H 0.5 V 18.5 A 18 18 0 0 1 18.5 0.5 Z" fill="#141619"/>\n'
        f'<line x1="1" y1="68" x2="{W - 1}" y2="68" stroke="{BORDER}" stroke-width="1"/>\n'
        f'<image href="{avatar_b64}" x="28" y="16" width="36" height="36" clip-path="url(#mini-av)"/>\n'
        f'<circle cx="46" cy="34" r="18" fill="none" stroke="{BORDER}" stroke-width="1.2"/>\n'
        f'<circle cx="59" cy="46" r="5" fill="{SAGE}" stroke="#141619" stroke-width="2"/>\n'
        f'<text x="78" y="31" class="bric" font-weight="700" font-size="16" fill="{TEXT}">{esc(display_name)}</text>\n'
        f'<text x="78" y="49" class="mono" font-size="11.5" fill="{SAGE}">{esc(status_str)}</text>\n'
        f'<text x="{W - 28}" y="39" text-anchor="end" class="mono" font-size="12" fill="{MUTED}">{esc(tag_str)}</text>\n'
        + "\n".join(rows_svg)
    )
    return make_svg(W, H, fonts, css, defs, body, "About Chat")


# ---------------------------------------------------------------------------
# Card 03: Tech Stack (36 Tools on 3 Tilted 3D Rings)
# ---------------------------------------------------------------------------

def render_card_03(engine: FontEngine, icons: dict[str, Any], cfg: dict[str, Any]) -> str:
    W, H = 1280, 520
    fonts = CardFonts(engine)

    title_tag = fonts.use("TECH STACK", "mono", 400)
    subtitle = fonts.use("36 tools orbiting across 3 tilted 3D planes", "bricolage", 700)

    rings = cfg["tech_rings"][:3]
    centers = [(232, 300, -15.0, 1, 22.0), (640, 300, 14.0, -1, 24.0), (1048, 300, -15.0, 1, 22.0)]
    rx, ry = 158.0, 74.0
    n_steps = 36

    back_elems: list[str] = []
    mid_elems: list[str] = []
    front_elems: list[str] = []

    for r_idx, (ring, (cx, cy, tilt_deg, direction, dur)) in enumerate(zip(rings, centers)):
        r_title = fonts.use(ring["title"], "mono", 400)
        r_col = ring["color"]
        tilt = math.radians(tilt_deg)
        ct, st = math.cos(tilt), math.sin(tilt)

        # Ring title above ring
        mid_elems.append(
            f'<text x="{cx}" y="114" text-anchor="middle" class="mono" font-size="12.5" letter-spacing="1.4" fill="{r_col}">{esc(r_title)}</text>'
        )
        # Tilted ellipse ring track + core
        mid_elems.append(
            f'<g transform="translate({cx},{cy}) rotate({tilt_deg})">'
            f'<ellipse cx="0" cy="0" rx="{rx}" ry="{ry}" fill="none" stroke="{r_col}" stroke-opacity="0.28" stroke-width="1.8"/>'
            f'<ellipse cx="0" cy="0" rx="{rx - 14}" ry="{ry - 8}" fill="none" stroke="{BORDER}" stroke-dasharray="4 6" stroke-width="1"/>'
            f'</g>'
        )
        core_lbl = fonts.use("12", "bricolage", 800)
        core_sub = fonts.use("TOOLS", "mono", 400)
        mid_elems.append(
            f'<g transform="translate({cx},{cy})">'
            f'<circle r="30" fill="#16181C" stroke="{r_col}" stroke-opacity="0.55" stroke-width="1.5"/>'
            f'<text x="0" y="3" text-anchor="middle" class="bric" font-weight="800" font-size="17" fill="{TEXT}">{esc(core_lbl)}</text>'
            f'<text x="0" y="16" text-anchor="middle" class="mono" font-size="8.5" fill="{r_col}">{esc(core_sub)}</text>'
            f'</g>'
        )

        items = ring["items"][:12]
        for i_idx, slug in enumerate(items):
            phase = (i_idx / len(items)) * 2 * math.pi
            ball_inner = (
                f'<ellipse cx="0" cy="19" rx="15" ry="4.5" fill="#000000" opacity="0.38"/>'
                f'<circle cx="0" cy="0" r="20" fill="url(#cream-ball)" stroke="#C7BEAE" stroke-width="0.9"/>'
                f'<ellipse cx="-6.5" cy="-7.5" rx="6.5" ry="3.5" transform="rotate(-28 -6.5 -7.5)" fill="#FFFFFF" opacity="0.72"/>'
                f'{render_icon(icons, slug, 0, 0, 21, on_cream=True)}'
            )
            if STATIC:
                x_e = rx * math.cos(phase)
                y_e = ry * math.sin(phase)
                px = cx + x_e * ct - y_e * st
                py = cy + x_e * st + y_e * ct
                z = math.sin(phase)
                sc = 0.72 + 0.42 * ((z + 1.0) / 2.0)
                op = 0.46 + 0.54 * ((z + 1.0) / 2.0)
                node = f'<g transform="translate({px:.1f},{py:.1f}) scale({sc:.3f})" opacity="{op:.2f}">{ball_inner}</g>'
                if z < 0:
                    back_elems.append(node)
                else:
                    front_elems.append(node)
                continue

            key_times: list[str] = []
            trans_vals: list[str] = []
            scale_vals: list[str] = []
            back_op_vals: list[str] = []
            front_op_vals: list[str] = []

            for s_idx in range(n_steps + 1):
                u = s_idx / n_steps
                theta = phase + direction * u * 2 * math.pi
                x_e = rx * math.cos(theta)
                y_e = ry * math.sin(theta)
                px = cx + x_e * ct - y_e * st
                py = cy + x_e * st + y_e * ct
                z = math.sin(theta)
                sc = 0.72 + 0.42 * ((z + 1.0) / 2.0)
                op = 0.44 + 0.56 * ((z + 1.0) / 2.0)

                key_times.append(f"{u:.4f}")
                trans_vals.append(f"{px:.1f} {py:.1f}")
                scale_vals.append(f"{sc:.3f}")
                if z < 0:
                    back_op_vals.append(f"{op:.2f}")
                    front_op_vals.append("0")
                else:
                    back_op_vals.append("0")
                    front_op_vals.append(f"{op:.2f}")

            kt = ";".join(key_times)
            tv = ";".join(trans_vals)
            sv = ";".join(scale_vals)
            bov = ";".join(back_op_vals)
            fov = ";".join(front_op_vals)

            back_elems.append(
                f'<g><g>{ball_inner}'
                f'<animateTransform attributeName="transform" type="scale" values="{sv}" keyTimes="{kt}" dur="{dur}s" repeatCount="indefinite"/>'
                f'</g>'
                f'<animateTransform attributeName="transform" type="translate" values="{tv}" keyTimes="{kt}" dur="{dur}s" repeatCount="indefinite"/>'
                f'<animate attributeName="opacity" values="{bov}" keyTimes="{kt}" calcMode="discrete" dur="{dur}s" repeatCount="indefinite"/>'
                f'</g>'
            )
            front_elems.append(
                f'<g><g>{ball_inner}'
                f'<animateTransform attributeName="transform" type="scale" values="{sv}" keyTimes="{kt}" dur="{dur}s" repeatCount="indefinite"/>'
                f'</g>'
                f'<animateTransform attributeName="transform" type="translate" values="{tv}" keyTimes="{kt}" dur="{dur}s" repeatCount="indefinite"/>'
                f'<animate attributeName="opacity" values="{fov}" keyTimes="{kt}" calcMode="discrete" dur="{dur}s" repeatCount="indefinite"/>'
                f'</g>'
            )

    defs = (
        '<radialGradient id="cream-ball" cx="34%" cy="28%" r="70%">'
        '<stop offset="0%" stop-color="#FFFFFF"/>'
        '<stop offset="52%" stop-color="#F2ECE2"/>'
        '<stop offset="100%" stop-color="#B7AD9E"/>'
        '</radialGradient>'
    )
    body = (
        f'<text x="36" y="42" class="mono" font-size="12" letter-spacing="1.6" fill="{TANGERINE}">{esc(title_tag)}</text>\n'
        f'<text x="36" y="70" class="bric" font-weight="700" font-size="24" fill="{TEXT}">{esc(subtitle)}</text>\n'
        + "\n".join(back_elems) + "\n"
        + "\n".join(mid_elems) + "\n"
        + "\n".join(front_elems)
    )
    return make_svg(W, H, fonts, "", defs, body, "Tech Stack 3D Rings")


# ---------------------------------------------------------------------------
# Card 04a: GitHub Stats (Isometric 3D Bars + Gold 3D Rank Coin)
# ---------------------------------------------------------------------------

def compute_rank(gh: dict[str, Any]) -> tuple[str, int]:
    score = (
        min(gh["commits"], 2500) * 0.03
        + min(gh["prs"], 200) * 0.25
        + min(gh["stars"], 1000) * 0.05
        + min(gh["followers"], 500) * 0.06
        + min(gh["repos"], 80) * 0.25
        + min(gh["issues"], 120) * 0.12
    )
    if score >= 95:
        return "S", 98
    if score >= 75:
        return "A+", 92
    if score >= 55:
        return "A", 85
    if score >= 40:
        return "A-", 78
    if score >= 25:
        return "B+", 70
    return "B", 60


def render_card_04a(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 630, 360
    fonts = CardFonts(engine)
    tag = fonts.use("GITHUB STATS", "mono", 400)
    title = fonts.use("All-time Impact", "bricolage", 700)

    metrics = [
        ("Commits", gh["commits"], TANGERINE),
        ("PRs", gh["prs"], BUTTER),
        ("Issues", gh["issues"], SAGE),
        ("Stars", gh["stars"], BLUSH),
        ("Repos", gh["repos"], TANGERINE),
        ("Contrib", gh["contributed_to"], BUTTER),
    ]
    max_val = max([m[1] for m in metrics] + [10])
    y_floor = 286.0
    bw_half = 20.0
    iso_y = 10.0

    # Isometric floor grid
    floor_lines = []
    for k in range(4):
        yf = y_floor - k * 28
        floor_lines.append(f'<line x1="34" y1="{yf}" x2="404" y2="{yf}" stroke="#1E2127" stroke-width="1"/>')

    bars_svg = []
    css_bars = []
    for i, (lbl, val, col) in enumerate(metrics):
        bx = 68.0 + i * 58.0
        bh = 24.0 + 132.0 * (math.log1p(val) / math.log1p(max_val))
        top_y = y_floor - bh
        col_l = shade_hex(col, -0.18)
        col_r = shade_hex(col, -0.36)

        l_u = fonts.use(lbl, "mono", 400)
        v_u = fonts.use(fmt_num(val), "mono", 400)

        # Bar polygons: Left face, Right face, Top diamond
        left_poly = f"{bx - bw_half},{y_floor - iso_y} {bx},{y_floor} {bx},{top_y} {bx - bw_half},{top_y - iso_y}"
        right_poly = f"{bx},{y_floor} {bx + bw_half},{y_floor - iso_y} {bx + bw_half},{top_y - iso_y} {bx},{top_y}"
        top_poly = f"{bx},{top_y - 2 * iso_y} {bx + bw_half},{top_y - iso_y} {bx},{top_y} {bx - bw_half},{top_y - iso_y}"

        delay = 0.15 + i * 0.12
        if not STATIC:
            css_bars.append(
                f".bar-{i} {{ transform-origin: {bx}px {y_floor}px; animation: barRise 1.1s cubic-bezier(.22,.85,.3,1) {delay:.2f}s both; }}\n"
                f".val-{i} {{ opacity: 0; animation: valPop 0.55s ease-out {delay + 0.55:.2f}s both; }}"
            )

        bars_svg.append(
            f'<g class="bar-{i} prm-show">'
            f'<polygon points="{left_poly}" fill="{col_l}"/>'
            f'<polygon points="{right_poly}" fill="{col_r}"/>'
            f'<polygon points="{top_poly}" fill="{col}"/>'
            f'</g>'
            f'<text x="{bx}" y="{top_y - 2 * iso_y - 8:.1f}" text-anchor="middle" class="mono val-{i} prm-show" font-size="11.5" fill="{TEXT}">{esc(v_u)}</text>'
            f'<text x="{bx}" y="{y_floor + 24}" text-anchor="middle" class="mono" font-size="10.5" fill="{MUTED}">{esc(l_u)}</text>'
        )

    # Gold 3D Rank Coin on right
    rank, pct = compute_rank(gh)
    rcx, rcy = 516, 186
    rank_u = fonts.use(rank, "bricolage", 800)
    rank_lbl = fonts.use("RANK", "mono", 400)
    pct_lbl = fonts.use(f"Top {100 - pct}%", "mono", 400)

    css = (
        "@keyframes barRise {\n"
        "  0% { transform: scaleY(0.06); opacity: 0.2; }\n"
        "  100% { transform: scaleY(1); opacity: 1; }\n"
        "}\n"
        "@keyframes valPop {\n"
        "  0% { opacity: 0; transform: translateY(8px); }\n"
        "  100% { opacity: 1; transform: translateY(0px); }\n"
        "}\n"
        "@keyframes coinFlip {\n"
        "  0%, 72%, 100% { transform: scaleX(1); }\n"
        "  84% { transform: scaleX(0.08); }\n"
        "}\n"
        ".coin-flip { transform-origin: 516px 186px; animation: coinFlip 6s ease-in-out infinite; }\n"
        + "\n".join(css_bars)
    )

    defs = (
        '<radialGradient id="gold-face" cx="35%" cy="30%" r="72%">'
        '<stop offset="0%" stop-color="#FFF5CC"/>'
        f'<stop offset="45%" stop-color="{BUTTER}"/>'
        '<stop offset="100%" stop-color="#B97B12"/>'
        '</radialGradient>'
        '<linearGradient id="gold-rim" x1="0%" y1="0%" x2="100%" y2="100%">'
        '<stop offset="0%" stop-color="#FFE89E"/>'
        '<stop offset="100%" stop-color="#8A5708"/>'
        '</linearGradient>'
    )

    body = (
        f'<text x="32" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{TANGERINE}">{esc(tag)}</text>\n'
        f'<text x="32" y="68" class="bric" font-weight="700" font-size="24" fill="{TEXT}">{esc(title)}</text>\n'
        + sample_pill(fonts, W - 24, 24, gh["is_sample"]) + "\n"
        + "\n".join(floor_lines) + "\n"
        + "\n".join(bars_svg) + "\n"
        # Coin shadow & 3D gold coin
        f'<ellipse cx="{rcx}" cy="{rcy + 72}" rx="44" ry="8" fill="#000000" opacity="0.45"/>\n'
        f'<g class="coin-flip prm-show">\n'
        f'<circle cx="{rcx + 5}" cy="{rcy + 4}" r="56" fill="#8A5708"/>\n'
        f'<circle cx="{rcx}" cy="{rcy}" r="56" fill="url(#gold-face)" stroke="url(#gold-rim)" stroke-width="3.5"/>\n'
        f'<circle cx="{rcx}" cy="{rcy}" r="46" fill="none" stroke="#8A5708" stroke-opacity="0.45" stroke-width="1.5" stroke-dasharray="4 3"/>\n'
        f'<text x="{rcx}" y="{rcy + 5}" text-anchor="middle" class="bric" font-weight="800" font-size="38" fill="#2A1B02">{esc(rank_u)}</text>\n'
        f'<text x="{rcx}" y="{rcy + 30}" text-anchor="middle" class="mono" font-size="10" letter-spacing="1.6" fill="#4D3306">{esc(rank_lbl)}</text>\n'
        f'</g>\n'
        f'<text x="{rcx}" y="{rcy + 98}" text-anchor="middle" class="mono" font-size="12" fill="{BUTTER}">{esc(pct_lbl)}</text>'
    )
    return make_svg(W, H, fonts, css, defs, body, "GitHub Stats")


# ---------------------------------------------------------------------------
# Card 04b: Most Used Languages (Tilted 3D Donut)
# ---------------------------------------------------------------------------

def arc_points(cx: float, cy: float, rx: float, ry: float, a0: float, a1: float, steps: int = 24) -> list[tuple[float, float]]:
    return [(cx + rx * math.cos(a0 + (a1 - a0) * i / steps), cy + ry * math.sin(a0 + (a1 - a0) * i / steps)) for i in range(steps + 1)]


def render_card_04b(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 630, 360
    fonts = CardFonts(engine)
    tag = fonts.use("MOST USED LANGUAGES", "mono", 400)
    title = fonts.use("Codebase Breakdown", "bricolage", 700)

    raw_langs = sorted(gh["languages"].items(), key=lambda kv: kv[1], reverse=True)
    if not raw_langs:
        raw_langs = [("TypeScript", 50), ("Python", 35), ("Go", 15)]
    top5 = raw_langs[:5]
    other_sum = sum(v for _, v in raw_langs[5:])
    if other_sum > 0:
        top5.append(("Other", other_sum))
    total_bytes = max(1, sum(v for _, v in top5))

    pal = [TANGERINE, BUTTER, SAGE, BLUSH, "#D9A773", "#7F8794"]
    cx, cy = 188.0, 206.0
    rx, ry = 128.0, 72.0
    rx_in, ry_in = 62.0, 35.0
    depth = 26.0

    slices: list[dict[str, Any]] = []
    ang_cur = -math.pi / 2
    for idx, (lname, val) in enumerate(top5):
        frac = val / total_bytes
        span = frac * 2 * math.pi
        slices.append({
            "idx": idx,
            "name": lname,
            "pct": frac * 100.0,
            "a0": ang_cur,
            "a1": ang_cur + span,
            "color": pal[idx % len(pal)],
        })
        ang_cur += span

    # Build 3D extruded donut walls + top faces
    donut_parts: list[str] = []
    css_slices: list[str] = []

    def build_slice_svg(s: dict[str, Any]) -> str:
        a0, a1, col = s["a0"], s["a1"], s["color"]
        wall_col = shade_hex(col, -0.35)
        inner_wall_col = shade_hex(col, -0.48)
        outer_pts = arc_points(cx, cy, rx, ry, a0, a1, 28)
        inner_pts = arc_points(cx, cy, rx_in, ry_in, a0, a1, 20)

        elems = []
        cut_wall_col = shade_hex(col, -0.42)
        # Radial cut-face end-walls at a0 and a1 so lifted slices look completely solid
        for ang_edge in (a0, a1):
            xi = cx + rx_in * math.cos(ang_edge)
            yi = cy + ry_in * math.sin(ang_edge)
            xo = cx + rx * math.cos(ang_edge)
            yo = cy + ry * math.sin(ang_edge)
            elems.append(
                f'<polygon points="{xi:.2f},{yi:.2f} {xo:.2f},{yo:.2f} '
                f'{xo:.2f},{yo + depth:.2f} {xi:.2f},{yi + depth:.2f}" '
                f'fill="{cut_wall_col}" stroke="{cut_wall_col}" stroke-width="0.6"/>'
            )

        # Inner wall (visible where sin(a) < 0, i.e., back half of donut hole)
        in_runs: list[list[tuple[float, float]]] = []
        cur_run: list[tuple[float, float]] = []
        for k in range(len(inner_pts)):
            amid = a0 + (a1 - a0) * k / max(1, len(inner_pts) - 1)
            if math.sin(amid) <= 0.05:
                cur_run.append(inner_pts[k])
            else:
                if len(cur_run) >= 2:
                    in_runs.append(cur_run)
                cur_run = []
        if len(cur_run) >= 2:
            in_runs.append(cur_run)
        for run in in_runs:
            d = (
                f"M {run[0][0]:.2f} {run[0][1]:.2f} "
                + " ".join(f"L {x:.2f} {y:.2f}" for x, y in run[1:])
                + " "
                + " ".join(f"L {x:.2f} {y + depth:.2f}" for x, y in reversed(run))
                + " Z"
            )
            elems.append(f'<path d="{d}" fill="{inner_wall_col}" stroke="{inner_wall_col}" stroke-width="0.6"/>')

        # Outer front wall (visible where sin(a) >= -0.05)
        out_runs: list[list[tuple[float, float]]] = []
        cur_run = []
        for k in range(len(outer_pts)):
            amid = a0 + (a1 - a0) * k / max(1, len(outer_pts) - 1)
            if math.sin(amid) >= -0.05:
                cur_run.append(outer_pts[k])
            else:
                if len(cur_run) >= 2:
                    out_runs.append(cur_run)
                cur_run = []
        if len(cur_run) >= 2:
            out_runs.append(cur_run)
        for run in out_runs:
            d = (
                f"M {run[0][0]:.2f} {run[0][1]:.2f} "
                + " ".join(f"L {x:.2f} {y:.2f}" for x, y in run[1:])
                + " "
                + " ".join(f"L {x:.2f} {y + depth:.2f}" for x, y in reversed(run))
                + " Z"
            )
            elems.append(f'<path d="{d}" fill="{wall_col}" stroke="{wall_col}" stroke-width="0.6"/>')

        # Top sector path
        top_path = (
            f"M {outer_pts[0][0]:.2f} {outer_pts[0][1]:.2f} "
            + " ".join(f"L {x:.2f} {y:.2f}" for x, y in outer_pts[1:])
            + " "
            + " ".join(f"L {x:.2f} {y:.2f}" for x, y in reversed(inner_pts))
            + " Z"
        )
        elems.append(f'<path d="{top_path}" fill="{col}" stroke="{BG}" stroke-width="1.2"/>')
        return "\n".join(elems)

    # Sort slices back-to-front by midpoint sin(angle), drawing top slice last so lift never clips
    sorted_slices = sorted(slices, key=lambda s: math.sin((s["a0"] + s["a1"]) / 2.0))
    for s in sorted_slices:
        idx = s["idx"]
        cls = f"slice-{idx}"
        if not STATIC:
            if idx == 0:
                css_slices.append(
                    f".{cls} {{ animation: sliceDrop 0.9s cubic-bezier(.22,.85,.3,1) 0.1s both, topLift 4.8s ease-in-out 1.1s infinite; }}"
                )
            else:
                css_slices.append(
                    f".{cls} {{ animation: sliceDrop 0.9s cubic-bezier(.22,.85,.3,1) {0.1 + idx * 0.12:.2f}s both; }}"
                )
        donut_parts.append(f'<g class="{cls} prm-show">\n{build_slice_svg(s)}\n</g>')

    # Legend on right
    lx = 354
    legend_rows = []
    for idx, s in enumerate(slices):
        ly = 118 + idx * 38
        ln_u = fonts.use(engine.truncate(s["name"], "bricolage", 700, 14, 130), "bricolage", 700)
        pct_u = fonts.use(f"{s['pct']:.1f}%", "mono", 400)
        bar_w = max(8.0, 210.0 * (s["pct"] / 100.0))
        legend_rows.append(
            f'<g transform="translate({lx},{ly})">'
            f'<circle cx="6" cy="7" r="5" fill="{s["color"]}"/>'
            f'<text x="20" y="12" class="bric" font-weight="700" font-size="14" fill="{TEXT}">{esc(ln_u)}</text>'
            f'<text x="234" y="12" text-anchor="end" class="mono" font-size="12.5" fill="{MUTED}">{esc(pct_u)}</text>'
            f'<rect x="20" y="20" width="214" height="4" rx="2" fill="#1C1E22"/>'
            f'<rect x="20" y="20" width="{bar_w:.1f}" height="4" rx="2" fill="{s["color"]}"/>'
            f'</g>'
        )

    css = (
        "@keyframes sliceDrop {\n"
        "  0% { opacity: 0; transform: translateY(-28px); }\n"
        "  25% { opacity: 1; }\n"
        "  100% { opacity: 1; transform: translateY(0px); }\n"
        "}\n"
        "@keyframes topLift {\n"
        "  0%, 100% { transform: translateY(0px); }\n"
        "  50% { transform: translateY(-10px); }\n"
        "}\n"
        + "\n".join(css_slices)
    )
    body = (
        f'<text x="32" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{BUTTER}">{esc(tag)}</text>\n'
        f'<text x="32" y="68" class="bric" font-weight="700" font-size="24" fill="{TEXT}">{esc(title)}</text>\n'
        + sample_pill(fonts, W - 24, 24, gh["is_sample"]) + "\n"
        f'<ellipse cx="{cx}" cy="{cy + depth + 16}" rx="{rx - 10}" ry="{ry - 14}" fill="#000000" opacity="0.35"/>\n'
        + "\n".join(donut_parts) + "\n"
        + "\n".join(legend_rows)
    )
    return make_svg(W, H, fonts, css, "", body, "Most Used Languages")


# ---------------------------------------------------------------------------
# Card 05: Streak Card
# ---------------------------------------------------------------------------

def render_card_05(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 1280, 250
    fonts = CardFonts(engine)
    st = compute_streaks(gh["days"])

    tot_v = fonts.use(fmt_num(st["total"]), "bricolage", 800)
    tot_l = fonts.use("TOTAL CONTRIBUTIONS", "mono", 400)
    tot_r = fonts.use(st["total_range"], "mono", 400)

    cur_v = fonts.use(str(st["current"]), "bricolage", 800)
    cur_l = fonts.use("CURRENT STREAK", "mono", 400)
    cur_r = fonts.use(st["current_range"], "mono", 400)

    lng_v = fonts.use(str(st["longest"]), "bricolage", 800)
    lng_l = fonts.use("LONGEST STREAK", "mono", 400)
    lng_r = fonts.use(st["longest_range"], "mono", 400)

    # Progress ring for current streak relative to longest (or 30d goal)
    ring_r = 66.0
    circ = 2 * math.pi * ring_r
    goal = max(30, st["longest"])
    fill_frac = clamp(st["current"] / max(1, goal), 0.08, 1.0)
    dash_target = circ * (1.0 - fill_frac)

    css = (
        "@keyframes flameFlicker {\n"
        "  0%, 100% { transform: scale(1) rotate(-2deg); }\n"
        "  35% { transform: scale(1.08, 1.14) rotate(3deg); }\n"
        "  70% { transform: scale(0.96, 1.04) rotate(-1deg); }\n"
        "}\n"
        f"@keyframes ringSweep {{ from {{ stroke-dashoffset: {circ:.1f}; }} to {{ stroke-dashoffset: {dash_target:.1f}; }} }}\n"
        ".flame { transform-box: fill-box; transform-origin: center bottom; animation: flameFlicker 1.4s ease-in-out infinite; }\n"
        ".streak-ring { animation: ringSweep 1.6s cubic-bezier(.22,.8,.28,1) both; }\n"
    )
    defs = (
        f'<linearGradient id="streak-grad" x1="0%" y1="0%" x2="100%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}"/>'
        f'<stop offset="100%" stop-color="{BUTTER}"/>'
        f'</linearGradient>'
    )

    body = (
        f'<line x1="426" y1="36" x2="426" y2="{H - 36}" stroke="{BORDER}" stroke-width="1"/>\n'
        f'<line x1="854" y1="36" x2="854" y2="{H - 36}" stroke="{BORDER}" stroke-width="1"/>\n'
        # Col 1: Total
        f'<text x="213" y="114" text-anchor="middle" class="bric" font-weight="800" font-size="56" fill="{TEXT}">{esc(tot_v)}</text>\n'
        f'<text x="213" y="150" text-anchor="middle" class="mono" font-size="12" letter-spacing="1.4" fill="{SAGE}">{esc(tot_l)}</text>\n'
        f'<text x="213" y="176" text-anchor="middle" class="mono" font-size="11.5" fill="{MUTED}">{esc(tot_r)}</text>\n'
        # Col 2: Current Streak + Ring + Flame
        f'<circle cx="640" cy="116" r="{ring_r}" fill="none" stroke="#1C1E22" stroke-width="7"/>\n'
        f'<circle cx="640" cy="116" r="{ring_r}" fill="none" stroke="url(#streak-grad)" stroke-width="7" stroke-linecap="round" '
        f'stroke-dasharray="{circ:.1f}" stroke-dashoffset="{dash_target:.1f}" transform="rotate(-90 640 116)" class="streak-ring"/>\n'
        # Flame badge at top of ring
        f'<circle cx="640" cy="48" r="17" fill="{BG}"/>\n'
        f'<g transform="translate(626, 30)"><g class="flame">'
        f'<path d="M14 2c1 6-3 9-3 13a5 5 0 0 0 10 0c0-4-2-7-3-9 2 1 6 5 6 10a10 10 0 1 1-20 0c0-6 5-10 10-14z" fill="{TANGERINE}"/>'
        f'<path d="M14 10c1 3-1 5-1 7a2.5 2.5 0 0 0 5 0c0-2-1-4-2-5 1 1 3 3 3 6a5 5 0 1 1-10 0c0-3 2-5 5-8z" fill="{BUTTER}"/>'
        f'</g></g>\n'
        f'<text x="640" y="132" text-anchor="middle" class="bric" font-weight="800" font-size="50" fill="{TANGERINE}">{esc(cur_v)}</text>\n'
        f'<text x="640" y="206" text-anchor="middle" class="mono" font-size="12" letter-spacing="1.4" fill="{BUTTER}">{esc(cur_l)}</text>\n'
        f'<text x="640" y="228" text-anchor="middle" class="mono" font-size="11.5" fill="{MUTED}">{esc(cur_r)}</text>\n'
        # Col 3: Longest Streak
        f'<text x="1067" y="114" text-anchor="middle" class="bric" font-weight="800" font-size="56" fill="{SAGE}">{esc(lng_v)}</text>\n'
        f'<text x="1067" y="150" text-anchor="middle" class="mono" font-size="12" letter-spacing="1.4" fill="{BLUSH}">{esc(lng_l)}</text>\n'
        f'<text x="1067" y="176" text-anchor="middle" class="mono" font-size="11.5" fill="{MUTED}">{esc(lng_r)}</text>\n'
        + sample_pill(fonts, W - 24, 20, gh["is_sample"])
    )
    return make_svg(W, H, fonts, css, defs, body, "Contribution Streak")


# ---------------------------------------------------------------------------
# Card 06: Contribution Tetris (53x7 Grid + Gantry Crane + Light Sweep Mask)
# ---------------------------------------------------------------------------

def render_card_06(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 1280, 386
    fonts = CardFonts(engine)

    tag = fonts.use("CONTRIBUTION TETRIS", "mono", 400)
    subtitle = fonts.use(f"{fmt_num(gh['total_contributions'])} contributions in the last year", "bricolage", 700)

    weeks = gh["weeks"][-53:]
    max_day = max([d["count"] for w in weeks for d in w] + [1])
    cell = 17.0
    gap = 4.5
    pitch = cell + gap  # 21.5
    x0 = 84.0
    y0 = 124.0

    busiest = {"count": -1, "date": "", "col": 0, "row": 0}
    today_pos = (0, 0)
    for c_idx, w in enumerate(weeks):
        for d in w:
            r_idx = d["weekday"]
            if d["count"] > busiest["count"]:
                busiest = {"count": d["count"], "date": d["date"], "col": c_idx, "row": r_idx}
            today_pos = (c_idx, r_idx)

    cells_svg: list[str] = []
    mask_rects: list[str] = []
    css_cols: list[str] = []
    month_labels: list[str] = []
    seen_months: set[tuple[int, int]] = set()

    for c_idx, w in enumerate(weeks):
        cx = x0 + c_idx * pitch
        # Month label check on first day of week
        if w:
            d0 = dt.date.fromisoformat(w[0]["date"])
            if (d0.year, d0.month) not in seen_months and d0.day <= 7:
                seen_months.add((d0.year, d0.month))
                mtxt = fonts.use(d0.strftime("%b"), "mono", 400)
                month_labels.append(f'<text x="{cx:.1f}" y="{y0 + 7 * pitch + 18:.1f}" class="mono" font-size="11" fill="{MUTED}">{esc(mtxt)}</text>')

        if not STATIC:
            # Column drop timing inside 16s loop synced with crane traverse (3%..45%)
            t_start = 3.0 + (c_idx / max(1, len(weeks) - 1)) * 42.0  # 3% .. 45%
            t_land = t_start + 5.0
            t_bounce = t_land + 2.0
            css_cols.append(
                f"@keyframes colDrop{c_idx} {{\n"
                f"  0%, {t_start:.2f}% {{ opacity: 0; transform: translateY(-48px) scale(0.92); }}\n"
                f"  {t_land:.2f}% {{ opacity: 1; transform: translateY(3px) scale(1); }}\n"
                f"  {t_bounce:.2f}%, 78% {{ opacity: 1; transform: translateY(0px) scale(1); }}\n"
                f"  86% {{ opacity: 0.9; transform: translateY(0px) scale(1.14); }}\n"
                f"  94%, 100% {{ opacity: 0; transform: translateY(0px) scale(0.2); }}\n"
                f"}}\n"
                f".col-{c_idx} {{ transform-box: fill-box; transform-origin: center; animation: colDrop{c_idx} 16s cubic-bezier(.2,.85,.35,1) infinite; }}"
            )

        col_cells = []
        for d in w:
            r_idx = d["weekday"]
            cy = y0 + r_idx * pitch
            col = heat_color(d["count"], max_day)
            col_cells.append(f'<rect x="{cx:.1f}" y="{cy:.1f}" width="{cell}" height="{cell}" rx="3.5" fill="{col}"/>')
            mask_rects.append(f'<rect x="{cx:.1f}" y="{cy:.1f}" width="{cell}" height="{cell}" rx="3.5" fill="#FFFFFF"/>')
            if c_idx == busiest["col"] and r_idx == busiest["row"]:
                col_cells.append(
                    f'<rect x="{cx - 2:.1f}" y="{cy - 2:.1f}" width="{cell + 4}" height="{cell + 4}" rx="4.5" fill="none" stroke="{TANGERINE}" stroke-width="1.6"/>'
                )
            if c_idx == today_pos[0] and r_idx == today_pos[1]:
                col_cells.append(
                    f'<rect x="{cx - 2:.1f}" y="{cy - 2:.1f}" width="{cell + 4}" height="{cell + 4}" rx="4.5" fill="none" stroke="{BUTTER}" stroke-width="1.6" class="today-ring"/>'
                )

        cells_svg.append(f'<g class="col-{c_idx} prm-show">\n' + "\n".join(col_cells) + '\n</g>')

    # Weekday labels
    wd_labels = []
    for r_idx, lbl in [(1, "Mon"), (3, "Wed"), (5, "Fri")]:
        t = fonts.use(lbl, "mono", 400)
        wd_labels.append(f'<text x="42" y="{y0 + r_idx * pitch + 13:.1f}" class="mono" font-size="11" fill="{MUTED}">{esc(t)}</text>')

    # Gantry crane synced to columns (rides rail y=78 from x0 to x0 + 52*pitch over 3%..45%)
    end_x = x0 + (len(weeks) - 1) * pitch
    crane_y = 78.0
    if not STATIC:
        crane_anim = (
            f'<animateTransform attributeName="transform" type="translate" '
            f'values="{x0:.1f} {crane_y};{x0:.1f} {crane_y};{end_x:.1f} {crane_y};{end_x:.1f} {crane_y};{x0:.1f} {crane_y}" '
            f'keyTimes="0;0.03;0.45;0.82;1" dur="16s" repeatCount="indefinite"/>'
        )
        # 9 rhythmic claw drops across the traverse (0.03..0.45), then parked
        n_drops = 9
        claw_vals = ["0 0"]
        claw_kt = ["0"]
        for d_idx in range(n_drops):
            t_a = 0.03 + (d_idx / n_drops) * 0.42
            t_m = t_a + 0.020
            t_b = t_a + 0.042
            claw_vals.extend(["0 0", "0 12", "0 0"])
            claw_kt.extend([f"{t_a:.3f}", f"{t_m:.3f}", f"{t_b:.3f}"])
        claw_vals.append("0 0")
        claw_kt.append("1")
        claw_anim = (
            f'<animateTransform attributeName="transform" type="translate" '
            f'values="{";".join(claw_vals)}" keyTimes="{";".join(claw_kt)}" dur="16s" repeatCount="indefinite"/>'
        )
        sweep_anim = (
            '<animateTransform attributeName="transform" type="translate" '
            'values="-260 0;-260 0;1420 0;1420 0" keyTimes="0;0.52;0.74;1" dur="16s" repeatCount="indefinite"/>'
        )
    else:
        crane_anim = claw_anim = sweep_anim = ""

    # Less-to-More legend
    less_t = fonts.use("Less", "mono", 400)
    more_t = fonts.use("More", "mono", 400)
    leg_x = W - 210
    leg_y = H - 36
    leg_swatches = [
        f'<rect x="{leg_x + 36 + i * 19}" y="{leg_y - 10}" width="13" height="13" rx="3" fill="{c}"/>'
        for i, c in enumerate(HEAT)
    ]

    # Busiest day cell highlight + non-overlapping Peak badge in bottom bar
    bx_cell = x0 + busiest["col"] * pitch
    by_cell = y0 + busiest["row"] * pitch
    b_date = dt.date.fromisoformat(busiest["date"]).strftime("%b %d") if busiest["date"] else "-"
    tip_txt = fonts.use(f"Peak: {busiest['count']} on {b_date}", "mono", 400)
    tip_w = fonts.measure(tip_txt, "mono", 400, 11) + 28
    tip_x = clamp(bx_cell + cell / 2 - tip_w / 2, x0, leg_x - tip_w - 24.0)
    tip_y = H - 52.0

    # Today pulse
    tx_c = x0 + today_pos[0] * pitch
    ty_c = y0 + today_pos[1] * pitch

    css = (
        "@keyframes todayPulse {\n"
        "  0%, 100% { stroke-opacity: 1; transform: scale(1); }\n"
        "  50% { stroke-opacity: 0.3; transform: scale(1.25); }\n"
        "}\n"
        ".today-ring { transform-box: fill-box; transform-origin: center; animation: todayPulse 1.8s ease-in-out infinite; }\n"
        + "\n".join(css_cols)
    )

    defs = (
        f'<mask id="tetris-mask">\n' + "\n".join(mask_rects) + '\n</mask>\n'
        '<linearGradient id="sweep-grad" x1="0%" y1="0%" x2="100%" y2="0%">'
        '<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '<stop offset="50%" stop-color="#FFF4D1" stop-opacity="0.55"/>'
        '<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '</linearGradient>'
    )

    crane_pos = f' transform="translate({end_x:.1f},{crane_y})"' if STATIC else ""
    body = (
        f'<text x="36" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{SAGE}">{esc(tag)}</text>\n'
        f'<text x="36" y="66" class="bric" font-weight="700" font-size="22" fill="{TEXT}">{esc(subtitle)}</text>\n'
        + sample_pill(fonts, W - 24, 24, gh["is_sample"]) + "\n"
        # Gantry rail
        f'<rect x="76" y="{crane_y + 4}" width="{end_x - x0 + 30:.1f}" height="4" rx="2" fill="#2A2E35"/>\n'
        f'<g{crane_pos}>\n{crane_anim}\n'
        f'<rect x="-6" y="0" width="29" height="11" rx="3" fill="{BUTTER}"/>\n'
        f'<circle cx="2" cy="5.5" r="2" fill="{BG}"/><circle cx="15" cy="5.5" r="2" fill="{BG}"/>\n'
        f'<g>\n{claw_anim}\n'
        f'<line x1="8.5" y1="11" x2="8.5" y2="23" stroke="{MUTED}" stroke-width="1.6"/>\n'
        f'<path d="M2 23 L8.5 19 L15 23 L13 29 M4 29 L2 23" fill="none" stroke="{BUTTER}" stroke-width="1.8" stroke-linecap="round"/>\n'
        f'<rect x="4.5" y="25" width="8" height="8" rx="1.5" fill="{TANGERINE}"/>\n'
        f'</g></g>\n'
        + "\n".join(wd_labels) + "\n"
        + "\n".join(cells_svg) + "\n"
        # Light sweep through cells via mask
        + (
            f'<g mask="url(#tetris-mask)">'
            f'<g><rect x="0" y="{y0 - 20}" width="190" height="200" fill="url(#sweep-grad)" transform="skewX(-22)"/>'
            f'{sweep_anim}</g></g>\n'
            if not STATIC else ""
        )
        # Peak badge in bottom bar (highlight rings live inside their respective columns)
        + f'<g transform="translate({tip_x:.1f},{tip_y:.1f})">'
        f'<rect width="{tip_w:.1f}" height="24" rx="6" fill="#16181C" stroke="{TANGERINE}" stroke-width="1"/>'
        f'<circle cx="12" cy="12" r="3.5" fill="{TANGERINE}"/>'
        f'<text x="{18 + (tip_w - 24) / 2:.1f}" y="15.5" text-anchor="middle" class="mono" font-size="11" fill="{TEXT}">{esc(tip_txt)}</text>'
        f'</g>\n'
        + "\n".join(month_labels) + "\n"
        f'<text x="{leg_x}" y="{leg_y}" class="mono" font-size="11" fill="{MUTED}">{esc(less_t)}</text>\n'
        + "\n".join(leg_swatches) + "\n"
        f'<text x="{leg_x + 154}" y="{leg_y}" class="mono" font-size="11" fill="{MUTED}">{esc(more_t)}</text>'
    )
    return make_svg(W, H, fonts, css, defs, body, "Contribution Tetris")


# ---------------------------------------------------------------------------
# Card 07: Contribution Activity (Last 60 Days 3D Extruded Ribbon)
# ---------------------------------------------------------------------------

def render_card_07(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 1280, 340
    fonts = CardFonts(engine)

    tag = fonts.use("CONTRIBUTION ACTIVITY", "mono", 400)
    title = fonts.use("Last 60 Days — 3D Elevation", "bricolage", 700)

    days60 = gh["days"][-60:]
    while len(days60) < 60:
        days60.insert(0, {"date": dt.date.today().isoformat(), "count": 0, "weekday": 0})
    counts = [d["count"] for d in days60]
    max_c = max(1, max(counts))

    x_left, x_right = 84.0, 1172.0
    y_floor = 294.0
    max_h = 144.0
    dx3d, dy3d = 18.0, -18.0

    # Isometric floor grid
    grid_lines = []
    for k in range(5):
        yg = y_floor - k * 8.0
        xg_off = k * 8.5
        grid_lines.append(f'<line x1="{x_left + xg_off:.1f}" y1="{yg:.1f}" x2="{x_right + xg_off:.1f}" y2="{yg:.1f}" stroke="#1E2026" stroke-width="1"/>')
    for k in range(13):
        xg = x_left + (x_right - x_left) * (k / 12.0)
        grid_lines.append(f'<line x1="{xg:.1f}" y1="{y_floor:.1f}" x2="{xg + dx3d + 6:.1f}" y2="{y_floor + dy3d - 6:.1f}" stroke="#1E2026" stroke-width="1"/>')

    pts: list[tuple[float, float, float]] = []
    peak_i = 0
    for i, c in enumerate(counts):
        px = x_left + (x_right - x_left) * (i / 59.0)
        h_val = (c / max_c) * max_h if c > 0 else 4.0
        py = y_floor - h_val
        pts.append((px, py, h_val))
        if c >= counts[peak_i]:
            peak_i = i

    # Front face path
    front_d = (
        f"M {x_left:.1f} {y_floor:.1f} "
        + " ".join(f"L {px:.2f} {py:.2f}" for px, py, _ in pts)
        + f" L {x_right:.1f} {y_floor:.1f} Z"
    )
    # Side right cap
    last_x, last_y, _ = pts[-1]
    side_cap = (
        f"{last_x:.2f},{last_y:.2f} {last_x + dx3d:.2f},{last_y + dy3d:.2f} "
        f"{last_x + dx3d:.2f},{y_floor + dy3d:.2f} {last_x:.2f},{y_floor:.2f}"
    )

    # Roof quads shaded Butter -> Tangerine by height; ridge follows front-top edge
    roof_quads = []
    ridge_pts = [(px, py) for px, py, _ in pts]
    for i in range(len(pts) - 1):
        x0, y0, h0 = pts[i]
        x1, y1, h1 = pts[i + 1]
        t_height = clamp(((h0 + h1) * 0.5) / max_h, 0.0, 1.0)
        q_col = mix_hex(TANGERINE, BUTTER, t_height)
        poly = f"{x0:.2f},{y0:.2f} {x1:.2f},{y1:.2f} {x1 + dx3d:.2f},{y1 + dy3d:.2f} {x0 + dx3d:.2f},{y0 + dy3d:.2f}"
        roof_quads.append(f'<polygon points="{poly}" fill="{q_col}" stroke="{q_col}" stroke-width="0.5"/>')
    ridge_d = f"M {ridge_pts[0][0]:.2f} {ridge_pts[0][1]:.2f} " + " ".join(f"L {x:.2f} {y:.2f}" for x, y in ridge_pts[1:])

    # Peak tag cleanly above the highest roof edge
    pk_x, pk_y = ridge_pts[peak_i]
    pk_date = dt.date.fromisoformat(days60[peak_i]["date"]).strftime("%b %d")
    pk_txt = fonts.use(f"Peak: {counts[peak_i]} ({pk_date})", "mono", 400)
    pk_w = fonts.measure(pk_txt, "mono", 400, 11) + 20
    pk_bx = clamp(pk_x - pk_w / 2, 36.0, W - 36.0 - pk_w)
    pk_by = clamp(pk_y + dy3d - 38.0, 44.0, 126.0)
    if pk_by < 82.0 and pk_bx < 420.0:
        pk_bx = clamp(420.0, 36.0, W - 36.0 - pk_w)

    # Date ticks
    d_start = fonts.use(dt.date.fromisoformat(days60[0]["date"]).strftime("%b %d"), "mono", 400)
    d_mid = fonts.use(dt.date.fromisoformat(days60[29]["date"]).strftime("%b %d"), "mono", 400)
    d_end = fonts.use(dt.date.fromisoformat(days60[-1]["date"]).strftime("%b %d"), "mono", 400)

    css = (
        f"@keyframes ribbonRise {{ 0% {{ transform: scaleY(0.06); opacity: 0.25; }} 100% {{ transform: scaleY(1); opacity: 1; }} }}\n"
        f".ribbon-grp {{ transform-origin: 640px {y_floor}px; animation: ribbonRise 1.25s cubic-bezier(.22,.85,.3,1) both; }}"
    )
    defs = (
        f'<linearGradient id="rib-front" x1="0%" y1="0%" x2="0%" y2="100%">'
        f'<stop offset="0%" stop-color="{TANGERINE}" stop-opacity="0.88"/>'
        f'<stop offset="65%" stop-color="#6B3112" stop-opacity="0.72"/>'
        f'<stop offset="100%" stop-color="{BG}" stop-opacity="0.25"/>'
        f'</linearGradient>'
    )
    rider = (
        f'<circle r="6" fill="#FFF7D6" stroke="{TANGERINE}" stroke-width="2.5">'
        f'<animateMotion dur="6.5s" repeatCount="indefinite" path="{ridge_d}"/>'
        f'</circle>'
        if not STATIC
        else f'<circle cx="{pk_x:.1f}" cy="{pk_y:.1f}" r="6" fill="#FFF7D6" stroke="{TANGERINE}" stroke-width="2.5"/>'
    )

    body = (
        f'<text x="36" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{TANGERINE}">{esc(tag)}</text>\n'
        f'<text x="36" y="68" class="bric" font-weight="700" font-size="23" fill="{TEXT}">{esc(title)}</text>\n'
        + sample_pill(fonts, W - 24, 24, gh["is_sample"]) + "\n"
        + "\n".join(grid_lines) + "\n"
        f'<g class="ribbon-grp prm-show">\n'
        f'<polygon points="{side_cap}" fill="#4A2510"/>\n'
        + "\n".join(roof_quads) + "\n"
        f'<path d="{front_d}" fill="url(#rib-front)"/>\n'
        f'<path d="{ridge_d}" fill="none" stroke="#FFF3C4" stroke-width="2" opacity="0.9"/>\n'
        f'{rider}\n'
        f'</g>\n'
        f'<line x1="{pk_x:.1f}" y1="{pk_y:.1f}" x2="{pk_x:.1f}" y2="{pk_by + 24:.1f}" stroke="{BUTTER}" stroke-width="1" stroke-dasharray="3 3"/>\n'
        f'<g transform="translate({pk_bx:.1f},{pk_by:.1f})">'
        f'<rect width="{pk_w:.1f}" height="24" rx="6" fill="{SURFACE}" stroke="{BUTTER}" stroke-width="1"/>'
        f'<text x="{pk_w / 2:.1f}" y="15.5" text-anchor="middle" class="mono" font-size="11" fill="{TEXT}">{esc(pk_txt)}</text>'
        f'</g>\n'
        f'<text x="{x_left}" y="{y_floor + 28}" class="mono" font-size="11" fill="{MUTED}">{esc(d_start)}</text>\n'
        f'<text x="{(x_left + x_right) / 2:.1f}" y="{y_floor + 28}" text-anchor="middle" class="mono" font-size="11" fill="{MUTED}">{esc(d_mid)}</text>\n'
        f'<text x="{x_right}" y="{y_floor + 28}" text-anchor="end" class="mono" font-size="11" fill="{MUTED}">{esc(d_end)}</text>'
    )
    return make_svg(W, H, fonts, css, defs, body, "Contribution Activity 3D Ribbon")


# ---------------------------------------------------------------------------
# Card 08: Trophy Cabinet (7 Auto-Ranked 3D Metal Trophies)
# ---------------------------------------------------------------------------

def render_card_08(engine: FontEngine, gh: dict[str, Any]) -> str:
    W, H = 1280, 356
    fonts = CardFonts(engine)
    tag = fonts.use("TROPHY CABINET", "mono", 400)
    title = fonts.use("7 Auto-Ranked Milestones", "bricolage", 700)

    specs = [
        ("Commits", gh["commits"], 400, 1000, fmt_num(gh["commits"])),
        ("Stars", gh["stars"], 50, 200, fmt_num(gh["stars"])),
        ("PRs", gh["prs"], 25, 80, fmt_num(gh["prs"])),
        ("Repos", gh["repos"], 15, 30, fmt_num(gh["repos"])),
        ("Followers", gh["followers"], 50, 200, fmt_num(gh["followers"])),
        ("Issues", gh["issues"], 20, 50, fmt_num(gh["issues"])),
        ("Years", gh["years"], 2, 4, f"{gh['years']:.1f}y"),
    ]

    metals = {
        "gold": ("#FFF3C4", BUTTER, "#B97B12", "#472E03", "S"),
        "silver": ("#FFFFFF", "#D8D6D0", "#7D7A74", "#1F1F22", "A"),
        "bronze": ("#FFE0CC", "#DF8B57", "#87431A", "#2E1405", "B"),
    }

    defs_list = [
        '<linearGradient id="spot-cone" x1="0%" y1="0%" x2="0%" y2="100%">'
        '<stop offset="0%" stop-color="#FFF5D6" stop-opacity="0.14"/>'
        '<stop offset="100%" stop-color="#FFF5D6" stop-opacity="0"/>'
        '</linearGradient>'
    ]
    for m_name, (hi, mid, lo, _, _) in metals.items():
        if STATIC:
            anim = ""
        else:
            anim = (
                '<animate attributeName="x1" values="-60%;100%;-60%" dur="5.5s" repeatCount="indefinite"/>'
                '<animate attributeName="x2" values="40%;200%;40%" dur="5.5s" repeatCount="indefinite"/>'
            )
        defs_list.append(
            f'<linearGradient id="cyl-{m_name}" x1="0%" y1="0%" x2="100%" y2="0%">'
            f'<stop offset="0%" stop-color="{lo}"/>'
            f'<stop offset="35%" stop-color="{mid}"/>'
            f'<stop offset="50%" stop-color="{hi}"/>'
            f'<stop offset="68%" stop-color="{mid}"/>'
            f'<stop offset="100%" stop-color="{lo}"/>'
            f'{anim}</linearGradient>'
        )

    trophies_svg = []
    for i, (lbl, val, silver_t, gold_t, val_str) in enumerate(specs):
        cx = 115.0 + i * 175.0
        if val >= gold_t:
            tier = "gold"
            prog = 1.0
        elif val >= silver_t:
            tier = "silver"
            prog = clamp((val - silver_t) / max(1, gold_t - silver_t), 0.15, 0.96)
        else:
            tier = "bronze"
            prog = clamp(val / max(1, silver_t), 0.12, 0.96)

        _, mid_col, lo_col, eng_col, rank_ch = metals[tier]
        rk_u = fonts.use(rank_ch, "bricolage", 800)
        lbl_u = fonts.use(lbl, "mono", 400)
        val_u = fonts.use(val_str, "bricolage", 700)
        tier_u = fonts.use(tier.upper(), "mono", 400)

        float_anim = (
            ""
            if STATIC
            else f'<animateTransform attributeName="transform" type="translate" values="0 0;0 -7;0 0" dur="{3.4 + (i % 3) * 0.5:.1f}s" begin="{i * 0.25:.2f}s" repeatCount="indefinite"/>'
        )
        trophies_svg.append(
            # Spotlight cone (below header title)
            f'<polygon points="{cx - 18:.1f},88 {cx + 18:.1f},88 {cx + 58:.1f},246 {cx - 58:.1f},246" fill="url(#spot-cone)"/>\n'
            # Floating 3D cup
            f'<g>{float_anim}'
            f'<g transform="translate({cx:.1f},162)">'
            # Handles
            f'<path d="M-24,-28 C-40,-28 -40,-4 -22,0" fill="none" stroke="{mid_col}" stroke-width="4.5" stroke-linecap="round"/>'
            f'<path d="M24,-28 C40,-28 40,-4 22,0" fill="none" stroke="{mid_col}" stroke-width="4.5" stroke-linecap="round"/>'
            # Chalice body
            f'<path d="M-25,-34 H25 L20,2 C18,16 8,22 0,22 C-8,22 -18,16 -20,2 Z" fill="url(#cyl-{tier})" stroke="{lo_col}" stroke-width="1"/>'
            f'<ellipse cx="0" cy="-34" rx="25" ry="5.5" fill="{mid_col}" stroke="{lo_col}" stroke-width="1"/>'
            # Stem & base
            f'<rect x="-5" y="21" width="10" height="16" fill="url(#cyl-{tier})"/>'
            f'<path d="M-16,37 H16 L20,45 H-20 Z" fill="url(#cyl-{tier})"/>'
            # Engraved rank
            f'<text x="0" y="2" text-anchor="middle" class="bric" font-weight="800" font-size="22" fill="{eng_col}" opacity="0.85">{esc(rk_u)}</text>'
            f'</g></g>\n'
            # Centered 3D Pedestal
            f'<g transform="translate({cx:.1f},236)">'
            f'<polygon points="-58,0 58,0 68,12 -68,12" fill="#23262C" stroke="{BORDER}" stroke-width="1"/>'
            f'<rect x="-68" y="12" width="136" height="46" rx="4" fill="#16181C" stroke="{BORDER}" stroke-width="1"/>'
            f'<text x="0" y="31" text-anchor="middle" class="bric" font-weight="700" font-size="16" fill="{TEXT}">{esc(val_u)}</text>'
            f'<text x="0" y="48" text-anchor="middle" class="mono" font-size="10.5" fill="{MUTED}">{esc(lbl_u)} • {esc(tier_u)}</text>'
            # Progress bar
            f'<rect x="-56" y="68" width="112" height="5" rx="2.5" fill="#1C1E22"/>'
            f'<rect x="-56" y="68" width="{112 * prog:.1f}" height="5" rx="2.5" fill="{mid_col}"/>'
            f'</g>'
        )

    body = (
        f'<text x="36" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{BUTTER}">{esc(tag)}</text>\n'
        f'<text x="36" y="68" class="bric" font-weight="700" font-size="23" fill="{TEXT}">{esc(title)}</text>\n'
        + sample_pill(fonts, W - 24, 24, gh["is_sample"]) + "\n"
        + "\n".join(trophies_svg)
    )
    return make_svg(W, H, fonts, "", "\n".join(defs_list), body, "Trophy Cabinet")


# ---------------------------------------------------------------------------
# Card 09: GitHub Achievements (Hexagon Badges + Original Glyphs)
# ---------------------------------------------------------------------------

def achievement_glyph(slug: str, accent: str) -> str:
    if "shark" in slug or "pull" in slug:
        return (
            f'<path d="M-16,12 Q-8,6 0,12 Q8,18 16,12" fill="none" stroke="{accent}" stroke-width="2.6" stroke-linecap="round"/>'
            f'<path d="M-4,8 C-4,-6 3,-15 11,-17 C7,-9 8,1 12,8 Z" fill="{TEXT}"/>'
        )
    if "quick" in slug:
        return f'<path d="M3,-18 L-11,2 H-1 L-5,18 L11,-2 H1 Z" fill="{accent}"/>'
    if "yolo" in slug:
        return (
            f'<path d="M0,-18 C8,-10 10,2 6,12 H-6 C-10,2 -8,-10 0,-18 Z" fill="{TEXT}"/>'
            f'<circle cx="0" cy="-4" r="3.8" fill="{BG}"/>'
            f'<path d="M-4,12 L0,20 L4,12 Z" fill="{accent}"/>'
        )
    if "pair" in slug:
        return (
            f'<line x1="-10" y1="6" x2="10" y2="-6" stroke="{accent}" stroke-width="2.5"/>'
            f'<circle cx="-10" cy="6" r="7" fill="{TEXT}"/>'
            f'<circle cx="10" cy="-6" r="7" fill="{accent}"/>'
        )
    if "star" in slug:
        return f'<path d="M0,-17 L4.6,-5.6 L17,-4.6 L7.5,3.5 L10.5,16 L0,9.2 L-10.5,16 L-7.5,3.5 L-17,-4.6 L-4.6,-5.6 Z" fill="{accent}"/>'
    # galaxy brain / generic
    return (
        f'<ellipse cx="0" cy="0" rx="17" ry="7" transform="rotate(30)" fill="none" stroke="{accent}" stroke-width="2"/>'
        f'<ellipse cx="0" cy="0" rx="17" ry="7" transform="rotate(-30)" fill="none" stroke="{TEXT}" stroke-width="2"/>'
        f'<circle cx="0" cy="0" r="4.5" fill="{accent}"/>'
    )


def hex_points(r: float) -> str:
    pts = []
    for k in range(6):
        a = math.radians(60 * k - 90)
        pts.append(f"{r * math.cos(a):.2f},{r * math.sin(a):.2f}")
    return " ".join(pts)


def render_card_09(engine: FontEngine, achievements: list[dict[str, Any]], is_sample: bool) -> str:
    W, H = 1280, 265
    fonts = CardFonts(engine)
    tag = fonts.use("GITHUB ACHIEVEMENTS", "mono", 400)
    title = fonts.use("Unlocked Badges & Tiers", "bricolage", 700)

    items = achievements[:6]
    n = max(1, len(items))
    slot = (W - 120.0) / n
    badges_svg = []
    css_rules = []

    for i, item in enumerate(items):
        cx = 60.0 + slot * (i + 0.5)
        cy = 152.0
        accent = ACCENTS[i % len(ACCENTS)]
        name_u = fonts.use(engine.truncate(item["name"], "bricolage", 700, 14, slot - 16), "bricolage", 700)
        tier = int(item.get("tier", 1))
        chip = ""
        if tier >= 2:
            t_u = fonts.use(f"x{tier}", "mono", 400)
            chip = (
                f'<g transform="translate(26,-44)">'
                f'<rect width="28" height="20" rx="10" fill="{accent}" stroke="{BG}" stroke-width="2"/>'
                f'<text x="14" y="13.5" text-anchor="middle" class="mono" font-size="10.5" fill="{BG}">{esc(t_u)}</text>'
                f'</g>'
            )

        if not STATIC:
            css_rules.append(
                f"@keyframes hexSpin{i} {{\n"
                f"  0% {{ opacity: 0.25; transform: scale(0.55) rotate(-90deg); }}\n"
                f"  12%, 74% {{ opacity: 1; transform: scale(1) rotate(0deg); }}\n"
                f"  80% {{ opacity: 1; transform: scaleX(0.08) rotate(0deg); }}\n"
                f"  86%, 100% {{ opacity: 1; transform: scaleX(1) rotate(0deg); }}\n"
                f"}}\n"
                f".hex-{i} {{ transform-origin: 0px 0px; animation: hexSpin{i} 8s ease-in-out {i * 0.25:.2f}s infinite both; }}"
            )

        badges_svg.append(
            f'<g transform="translate({cx:.1f},{cy:.1f})">'
            f'<g class="hex-{i} prm-show">'
            f'<polygon points="{hex_points(50)}" fill="#16181C" stroke="{accent}" stroke-width="2.4"/>'
            f'<polygon points="{hex_points(42)}" fill="#1B1E23" stroke="{BORDER}" stroke-width="1"/>'
            f'{achievement_glyph(item["slug"], accent)}'
            f'{chip}'
            f'</g>'
            f'<text x="0" y="74" text-anchor="middle" class="bric" font-weight="700" font-size="14" fill="{TEXT}">{esc(name_u)}</text>'
            f'</g>'
        )

    body = (
        f'<text x="36" y="40" class="mono" font-size="12" letter-spacing="1.5" fill="{BLUSH}">{esc(tag)}</text>\n'
        f'<text x="36" y="68" class="bric" font-weight="700" font-size="23" fill="{TEXT}">{esc(title)}</text>\n'
        + sample_pill(fonts, W - 24, 24, is_sample) + "\n"
        + "\n".join(badges_svg)
    )
    return make_svg(W, H, fonts, "\n".join(css_rules), "", body, "GitHub Achievements")


# ---------------------------------------------------------------------------
# Card 10: Competitive Programming (4 Solid-Colour Cards)
# ---------------------------------------------------------------------------

def render_card_10(engine: FontEngine, icons: dict[str, Any], cfg: dict[str, Any]) -> str:
    W, H = 1280, 240
    fonts = CardFonts(engine)
    cw, ch, gap = 302.0, 214.0, 24.0
    cards_svg = []
    css_rules = []
    defs_list = [
        '<linearGradient id="card-shine" x1="0%" y1="0%" x2="100%" y2="0%">'
        '<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '<stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.32"/>'
        '<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '</linearGradient>'
    ]

    for i, cp in enumerate(cfg["competitive"][:4]):
        x = i * (cw + gap)
        y = 13.0
        col = cp["color"]
        nm_u = fonts.use(cp["name"], "bricolage", 700)
        hd_u = fonts.use(cp["handle"], "mono", 400)
        sv_u = fonts.use(cp["stat_value"], "bricolage", 800)
        sl_u = fonts.use(cp["stat_label"], "bricolage", 700)
        sb_u = fonts.use(cp["sub_label"], "mono", 400)
        prog = clamp(float(cp.get("progress", 0.75)), 0.1, 1.0)

        defs_list.append(f'<clipPath id="cp-clip-{i}"><rect x="0" y="0" width="{cw}" height="{ch}" rx="{RADIUS}"/></clipPath>')
        if not STATIC:
            css_rules.append(
                f".cp-float-{i} {{ animation: cpFloat 4.4s ease-in-out {i * 0.45:.2f}s infinite; }}\n"
                f".cp-shine-{i} {{ animation: cpShine 5.5s ease-in-out {i * 0.7:.2f}s infinite; }}"
            )

        cards_svg.append(
            f'<g transform="translate({x:.1f},{y:.1f})">'
            f'<g class="cp-float-{i} prm-show">'
            f'<rect width="{cw}" height="{ch}" rx="{RADIUS}" fill="{col}"/>'
            f'<g clip-path="url(#cp-clip-{i})">'
            # Big faded logo watermark
            f'{render_icon(icons, cp["slug"], cw - 36, ch - 44, 136, fill=BG, opacity=0.11)}'
            # Shine sweep
            + (f'<g transform="skewX(-22)"><rect x="-120" y="-20" width="95" height="{ch + 40}" fill="url(#card-shine)" class="cp-shine-{i} prm-hide"/></g>' if not STATIC else "")
            + f'</g>'
            # Content
            f'<g transform="translate(22, 22)">'
            f'<rect width="34" height="34" rx="10" fill="{BG}" fill-opacity="0.14"/>'
            f'{render_icon(icons, cp["slug"], 17, 17, 20, fill=BG)}'
            f'<text x="44" y="16" class="bric" font-weight="700" font-size="16" fill="{BG}">{esc(nm_u)}</text>'
            f'<text x="44" y="32" class="mono" font-size="11" fill="#2B251E">{esc(hd_u)}</text>'
            f'</g>'
            f'<text x="22" y="114" class="bric" font-weight="800" font-size="38" fill="{BG}">{esc(sv_u)}</text>'
            f'<text x="22" y="140" class="bric" font-weight="700" font-size="14.5" fill="{BG}">{esc(sl_u)}</text>'
            f'<text x="22" y="162" class="mono" font-size="11" fill="#2B251E">{esc(sb_u)}</text>'
            # Progress bar
            f'<rect x="22" y="182" width="{cw - 44}" height="7" rx="3.5" fill="{BG}" fill-opacity="0.18"/>'
            f'<rect x="22" y="182" width="{(cw - 44) * prog:.1f}" height="7" rx="3.5" fill="{BG}"/>'
            f'</g></g>'
        )

    css = (
        "@keyframes cpFloat { 0%, 100% { transform: translateY(0px); } 50% { transform: translateY(-6px); } }\n"
        "@keyframes cpShine { 0%, 60% { transform: translateX(-80px); opacity: 0; } 72% { opacity: 1; } 90%, 100% { transform: translateX(460px); opacity: 0; } }\n"
        + "\n".join(css_rules)
    )
    return make_svg(W, H, fonts, css, "\n".join(defs_list), "\n".join(cards_svg), "Competitive Programming", transparent=True)


# ---------------------------------------------------------------------------
# Card 11: 4 Pinned-Repo Style Project Cards (630px half cards)
# ---------------------------------------------------------------------------

def render_card_11_project(engine: FontEngine, icons: dict[str, Any], proj: dict[str, Any], idx: int) -> str:
    W, H = 630, 232
    fonts = CardFonts(engine)
    col = proj["color"]

    pub_txt = fonts.use("Public", "mono", 400)
    pub_w = fonts.measure(pub_txt, "mono", 400, 10.5) + 18

    stars_u = fonts.use(f"★ {proj.get('stars', 0)}", "mono", 400)
    forks_u = fonts.use(f"⑂ {proj.get('forks', 0)}", "mono", 400)
    meta_w = fonts.measure(f"{stars_u}   {forks_u}", "mono", 400, 12)
    max_name_w = max(140.0, W - 28 - meta_w - 16 - pub_w - 14 - 54)
    pname = fonts.use(engine.truncate(proj["name"], "bricolage", 800, 23, max_name_w), "bricolage", 800)

    desc_lines = engine.wrap(proj["description"], "bricolage", 500, 15, W - 56, max_lines=2)
    for ln in desc_lines:
        fonts.use(ln, "bricolage", 500)

    lang_u = fonts.use(proj["language"], "mono", 400)
    lang_w = fonts.measure(lang_u, "mono", 400, 11.5) + 32

    name_w = fonts.measure(pname, "bricolage", 800, 23)
    pub_x = 54 + name_w + 14

    # Tech chips on bottom right
    tech_chips = []
    tx = 28 + lang_w + 12
    for slug in proj.get("tech", [])[:4]:
        tech_chips.append(
            f'<g transform="translate({tx:.1f}, 172)">'
            f'<rect width="34" height="30" rx="8" fill="{BG}" fill-opacity="0.14"/>'
            f'{render_icon(icons, slug, 17, 15, 17, fill=BG)}'
            f'</g>'
        )
        tx += 42

    css = (
        "@keyframes pShine { 0%, 62% { transform: translateX(-120px); opacity: 0; } 75% { opacity: 1; } 92%, 100% { transform: translateX(800px); opacity: 0; } }\n"
        f".p-shine {{ animation: pShine 6s ease-in-out {idx * 0.6:.1f}s infinite; }}"
    )
    defs = (
        f'<clipPath id="proj-clip-{idx}"><rect width="{W}" height="{H}" rx="{RADIUS}"/></clipPath>'
        '<linearGradient id="proj-shine" x1="0%" y1="0%" x2="100%" y2="0%">'
        '<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '<stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.28"/>'
        '<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        '</linearGradient>'
    )
    body = (
        f'<rect width="{W}" height="{H}" rx="{RADIUS}" fill="{col}"/>\n'
        f'<g clip-path="url(#proj-clip-{idx})">'
        + (f'<g transform="skewX(-20)"><rect x="-120" y="-20" width="120" height="{H + 40}" fill="url(#proj-shine)" class="p-shine prm-hide"/></g>' if not STATIC else "")
        + f'</g>\n'
        # Repo bookmark glyph
        f'<path d="M30,28 H44 V48 H30 Z M33,28 V48" fill="none" stroke="{BG}" stroke-width="2" stroke-linejoin="round"/>\n'
        f'<text x="54" y="45" class="bric" font-weight="800" font-size="23" fill="{BG}">{esc(pname)}</text>\n'
        f'<rect x="{pub_x:.1f}" y="27" width="{pub_w:.1f}" height="22" rx="11" fill="none" stroke="{BG}" stroke-opacity="0.45" stroke-width="1.2"/>\n'
        f'<text x="{pub_x + pub_w / 2:.1f}" y="41.5" text-anchor="middle" class="mono" font-size="10.5" fill="{BG}">{esc(pub_txt)}</text>\n'
        f'<text x="{W - 28}" y="44" text-anchor="end" class="mono" font-size="12" fill="#2A241D">{esc(stars_u)}   {esc(forks_u)}</text>\n'
        # Description (2 lines)
        + "\n".join(
            f'<text x="28" y="{94 + li * 24}" class="bric" font-weight="500" font-size="15.5" fill="#1A1815">{esc(ln)}</text>'
            for li, ln in enumerate(desc_lines)
        )
        # Language pill
        + f'\n<g transform="translate(28, 172)">'
        f'<rect width="{lang_w:.1f}" height="30" rx="15" fill="{BG}"/>'
        f'<circle cx="15" cy="15" r="4.5" fill="{col}"/>'
        f'<text x="26" y="19" class="mono" font-size="11.5" fill="{TEXT}">{esc(lang_u)}</text>'
        f'</g>\n'
        + "\n".join(tech_chips)
    )
    return make_svg(W, H, fonts, css, defs, body, f"Project {proj['name']}", transparent=True)


# ---------------------------------------------------------------------------
# Card 12: 7 Link Buttons + Monospace Typewriter Footer
# ---------------------------------------------------------------------------

def render_card_12_button(engine: FontEngine, icons: dict[str, Any], link: dict[str, Any], idx: int) -> str:
    W, H = 172, 56
    fonts = CardFonts(engine)
    lbl = fonts.use(link["label"], "bricolage", 700)
    tw = fonts.measure(lbl, "bricolage", 700, 14)
    total_w = 22 + 8 + tw
    sx = (W - total_w) / 2.0
    acc = link["accent"]

    css = (
        "@keyframes glowPulse { 0%, 100% { opacity: 0.55; } 50% { opacity: 1; } }\n"
        f".btn-glow {{ animation: glowPulse 2.8s ease-in-out {idx * 0.25:.2f}s infinite; }}"
    )
    defs = (
        '<filter id="ul-glow" x="-20%" y="-80%" width="140%" height="260%">'
        '<feGaussianBlur stdDeviation="3.5" result="blur"/>'
        '<feMerge><feMergeNode in="blur"/><feMergeNode in="SourceGraphic"/></feMerge>'
        '</filter>'
    )
    body = (
        f'{render_icon(icons, link["slug"], sx + 11, 26, 19)}\n'
        f'<text x="{sx + 28:.1f}" y="31" class="bric" font-weight="700" font-size="14" fill="{TEXT}">{esc(lbl)}</text>\n'
        f'<rect x="20" y="{H - 7}" width="{W - 40}" height="3" rx="1.5" fill="{acc}" filter="url(#ul-glow)" class="btn-glow"/>'
    )
    return make_svg(W, H, fonts, css, defs, body, f"Link {link['label']}")


def render_card_12_footer(engine: FontEngine) -> str:
    W, H = 1280, 74
    fonts = CardFonts(engine)
    prompt = fonts.use("~/github $ ", "mono", 400)
    msg = fonts.use("Thanks for stopping by - let's build something that scales.", "mono", 400)
    sz = 16.0
    pw = fonts.measure(prompt, "mono", 400, sz)
    mw = fonts.measure(msg, "mono", 400, sz)
    total_w = pw + mw + 16
    start_x = (W - total_w) / 2.0
    msg_x = start_x + pw
    n_chars = len(msg)

    if STATIC:
        css = ""
        msg_el = (
            f'<text x="{msg_x:.1f}" y="43" class="mono" font-size="{sz}" fill="{TEXT}">{esc(msg)}</text>'
            f'<rect x="{msg_x + mw + 5:.1f}" y="28" width="10" height="19" rx="2" fill="{TANGERINE}"/>'
        )
    else:
        css = (
            f"@keyframes footType {{\n"
            f"  0%, 6% {{ clip-path: inset(0 {mw + 4:.1f}px 0 0); }}\n"
            f"  48%, 88% {{ clip-path: inset(0 0px 0 0); }}\n"
            f"  96%, 100% {{ clip-path: inset(0 {mw + 4:.1f}px 0 0); }}\n"
            f"}}\n"
            f"@keyframes footCur {{\n"
            f"  0%, 6% {{ transform: translateX(0px); }}\n"
            f"  48%, 88% {{ transform: translateX({mw + 4:.1f}px); }}\n"
            f"  96%, 100% {{ transform: translateX(0px); }}\n"
            f"}}\n"
            f".foot-msg {{ animation: footType 10s steps({n_chars}, end) infinite; }}\n"
            f".foot-cur {{ animation: footCur 10s steps({n_chars}, end) infinite; }}\n"
        )
        msg_el = (
            f'<text x="{msg_x:.1f}" y="43" class="mono foot-msg prm-show" font-size="{sz}" fill="{TEXT}">{esc(msg)}</text>'
            f'<rect x="{msg_x:.1f}" y="28" width="10" height="19" rx="2" fill="{TANGERINE}" class="foot-cur prm-hide"/>'
        )

    body = (
        f'<text x="{start_x:.1f}" y="43" class="mono" font-size="{sz}" fill="{TANGERINE}">{esc(prompt)}</text>\n'
        + msg_el
    )
    return make_svg(W, H, fonts, css, "", body, "Profile Footer")


# ---------------------------------------------------------------------------
# Main Entrypoint
# ---------------------------------------------------------------------------

def main() -> None:
    CARDS_DIR.mkdir(parents=True, exist_ok=True)
    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    icons = json.loads(ICONS_PATH.read_text(encoding="utf-8"))
    engine = FontEngine()

    username = os.environ.get("GITHUB_USERNAME") or cfg.get("username", "USERNAME")
    token = os.environ.get("GITHUB_TOKEN")

    gh = fetch_github_data(username, token)
    achievements, ach_sample = fetch_achievements(username)
    avatar_b64, tiles = load_avatar_and_tiles(gh.get("avatar_url"), username)

    outputs: dict[str, str] = {
        "01-header.svg": render_card_01(engine, icons, cfg, gh, avatar_b64, tiles),
        "02-about.svg": render_card_02(engine, cfg, gh, avatar_b64),
        "03-tech-stack.svg": render_card_03(engine, icons, cfg),
        "04a-stats.svg": render_card_04a(engine, gh),
        "04b-languages.svg": render_card_04b(engine, gh),
        "05-streak.svg": render_card_05(engine, gh),
        "06-tetris.svg": render_card_06(engine, gh),
        "07-activity.svg": render_card_07(engine, gh),
        "08-trophies.svg": render_card_08(engine, gh),
        "09-achievements.svg": render_card_09(engine, achievements, ach_sample),
        "10-competitive.svg": render_card_10(engine, icons, cfg),
        "12h-footer.svg": render_card_12_footer(engine),
    }

    for idx, proj in enumerate(cfg["projects"][:4]):
        letter = chr(ord("a") + idx)
        outputs[f"11{letter}-project-{idx + 1}.svg"] = render_card_11_project(engine, icons, proj, idx)

    for idx, link in enumerate(cfg["links"][:7]):
        letter = chr(ord("a") + idx)
        outputs[f"12{letter}-btn-{link['slug']}.svg"] = render_card_12_button(engine, icons, link, idx)

    for stale in CARDS_DIR.glob("*.svg"):
        stale.unlink()
    for fname, svg in sorted(outputs.items()):
        (CARDS_DIR / fname).write_text(svg, encoding="utf-8")

    mode = "STATIC" if STATIC else "ANIMATED"
    src = "SAMPLE" if gh["is_sample"] else f"LIVE({username})"
    print(f"Rendered {len(outputs)} cards into {CARDS_DIR} [{mode}, {src}]")


if __name__ == "__main__":
    main()
