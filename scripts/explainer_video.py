"""Explainer animation for verified-cosmos (docs/verified-cosmos.mp4). Needs matplotlib, numpy,
ffmpeg and the Latin Modern fonts (texlive). Usage: python scripts/explainer_video.py all; then concat scenes/*.mp4."""
from __future__ import annotations

import math
import subprocess
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Circle, Ellipse, FancyBboxPatch, Rectangle
import numpy as np

W, H, FPS = 1280, 720, 30
import os as _os
_LMDIR = _os.environ.get("LM_FONT_DIR", "/usr/share/texmf/fonts/opentype/public/lm")
LM = f"{_LMDIR}/lmroman10-regular.otf"
LMB = f"{_LMDIR}/lmroman10-bold.otf"
MONO = f"{_LMDIR}/lmmono10-regular.otf"
for f in (LM, LMB, MONO):
    fm.fontManager.addfont(f)
plt.rcParams.update({"mathtext.fontset": "cm", "font.family": "Latin Modern Roman"})

BG = "#0e0e12"
WHITE = "#ECECEC"
GREY = "#7d7d86"
BLUE = "#58C4DD"
YELLOW = "#FFD54F"
GREEN = "#83C167"
RED = "#FC6255"
PURPLE = "#9A72AC"


def smooth(x):
    x = min(max(x, 0.0), 1.0)
    return x * x * (3 - 2 * x)


def ramp(t, a, b):
    return smooth((t - a) / (b - a)) if b > a else float(t >= a)


def fig_ax():
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=100, facecolor=BG)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.set_facecolor(BG)
    ax.axis("off")
    return fig, ax


def text(ax, x, y, s, size=28, color=WHITE, alpha=1.0, ha="center", va="center", weight="normal", family=None, **kw):
    if alpha <= 0.001:
        return
    ax.text(x, y, s, fontsize=size, color=color, alpha=min(alpha, 1), ha=ha, va=va, weight=weight,
            family=family or "Latin Modern Roman", **kw)


# ------------------------------------------------------------------ scenes
def s_title(ax, t):
    a = ramp(t, 0.2, 1.4)
    text(ax, 8, 5.2, "Can a proof checker find a black hole?", 40, alpha=a)
    text(ax, 8, 4.1, "Gaia DR4  ·  Lean 4  ·  26 dormant black holes", 24, GREY, alpha=ramp(t, 1.2, 2.4))
    # a few faint stars
    rng = np.random.default_rng(3)
    xs, ys, ss = rng.uniform(0, 16, 90), rng.uniform(0, 9, 90), rng.uniform(1, 6, 90)
    ax.scatter(xs, ys, s=ss, c=WHITE, alpha=0.25 * ramp(t, 0, 1.5), lw=0)
    fade = 1 - ramp(t, 5.2, 6.0)
    if fade < 1:
        ax.add_patch(Rectangle((0, 0), 16, 9, color=BG, alpha=1 - fade, zorder=10))


def s_wobble(ax, t):
    cx, cy = 4.4, 4.5
    q = 0.38                               # star's share of the separation: companion is heavier
    a_sep = 4.6
    w = 2 * math.pi / 4.0                  # one orbit every 4 s
    th = w * t
    star = (cx + q * a_sep * math.cos(th), cy + 0.55 * q * a_sep * math.sin(th))
    comp = (cx - (1 - q) * a_sep * math.cos(th), cy - 0.55 * (1 - q) * a_sep * math.sin(th))
    # traced photocentre ellipse
    n = int(min(t, 4.0) / 4.0 * 200)
    if n > 1:
        ph = np.linspace(0, th if t < 4 else 2 * math.pi, n)
        ax.plot(cx + q * a_sep * np.cos(ph), cy + 0.55 * q * a_sep * np.sin(ph), color=YELLOW, lw=2.2, alpha=0.8)
    # companion: invisible at first, revealed later
    rev = ramp(t, 6.0, 7.2)
    if rev > 0:
        ax.add_patch(Circle(comp, 0.22, color="#000000", zorder=4, alpha=rev))
        ax.add_patch(Circle(comp, 0.26, fill=False, ec=BLUE, lw=2, zorder=4, alpha=rev))
        ph = np.linspace(0, 2 * math.pi, 200)
        ax.plot(cx - (1 - q) * a_sep * np.cos(ph), cy - 0.55 * (1 - q) * a_sep * np.sin(ph), color=BLUE,
                lw=1.2, ls=":", alpha=0.6 * rev)
        text(ax, comp[0], comp[1] + 0.55, "unseen companion", 18, BLUE, alpha=rev)
    ax.add_patch(Circle(star, 0.17, color=YELLOW, zorder=5))
    ax.add_patch(Circle(star, 0.32, color=YELLOW, alpha=0.15, zorder=5))
    ax.plot([cx], [cy], marker="+", color=GREY, ms=10)
    # a0 label
    la = ramp(t, 3.0, 4.0)
    ax.annotate("", xy=(cx + q * a_sep, cy), xytext=(cx, cy),
                arrowprops=dict(arrowstyle="<->", color=WHITE, lw=1.5, alpha=la))
    text(ax, cx + q * a_sep / 2, cy + 0.32, r"$a_0$", 26, alpha=la)
    # right side: what Gaia measures
    x0 = 10.0
    text(ax, x0, 7.6, "Gaia measures", 28, GREY, alpha=ramp(t, 1.0, 2.0), ha="left")
    items = [(r"$a_0$", "size of the star's wobble"), (r"$\varpi$", "parallax (distance)"),
             (r"$P$", "orbital period")]
    for i, (sym, lab) in enumerate(items):
        al = ramp(t, 1.6 + 0.6 * i, 2.4 + 0.6 * i)
        text(ax, x0 + 0.2, 6.7 - 0.75 * i, sym, 30, YELLOW, alpha=al, ha="left")
        text(ax, x0 + 1.1, 6.7 - 0.75 * i, lab, 22, WHITE, alpha=al, ha="left")
    ka = ramp(t, 7.5, 8.8)
    text(ax, 12.2, 3.6, "Kepler's third law", 24, GREY, alpha=ka)
    text(ax, 12.2, 2.6, r"$\frac{M_2^3}{(M_1+M_2)^2} \;=\; \frac{a_0^3}{\varpi^3\,P^2}$", 38, alpha=ka)
    text(ax, 12.2, 1.3, r"so $a_0,\ \varpi,\ P$  give a lower limit on $M_2$", 22, WHITE, alpha=ramp(t, 9.2, 10.2))


def number_line(ax, y, label, lo, c, hi, worst, t, t0, color):
    a = ramp(t, t0, t0 + 0.8)
    x1, x2 = 6.0, 13.0

    def X(v):
        return x1 + (v - lo) / (hi - lo) * (x2 - x1)

    ax.plot([x1 - 0.4, x2 + 0.4], [y, y], color=GREY, lw=1.5, alpha=a)
    sig = (hi - lo) / 6
    ax.add_patch(Rectangle((X(c - 3 * sig), y - 0.12), X(c + 3 * sig) - X(c - 3 * sig), 0.24,
                           color=color, alpha=0.25 * a, lw=0))
    text(ax, 4.6, y, label, 30, color, alpha=a, ha="right")
    for k, s in ((-3, r"$-3\sigma$"), (3, r"$+3\sigma$")):
        text(ax, X(c + k * sig), y - 0.45, s, 16, GREY, alpha=a)
    # marker slides from centre to the worst end
    m = ramp(t, t0 + 1.4, t0 + 2.6)
    target = c - 3 * sig if worst == "low" else c + 3 * sig
    v = c + (target - c) * m
    ax.plot([X(v)], [y], marker="o", ms=11, color=color, alpha=a, zorder=6)
    if m > 0.98:
        text(ax, X(v) + (-0.15 if worst == "low" else 0.15), y + 0.42, "worst case", 16, color,
             ha="right" if worst == "low" else "left")


def s_worst(ax, t):
    text(ax, 8, 8.1, "Every measurement has an error bar.", 30, alpha=ramp(t, 0.2, 1.0))
    text(ax, 8, 7.35, "Push each one to the end that makes the companion lightest.", 24, GREY,
         alpha=ramp(t, 1.0, 1.8))
    number_line(ax, 5.8, r"$a_0$", 0, 0.5, 1, "low", t, 1.6, YELLOW)
    number_line(ax, 4.4, r"$\varpi$", 0, 0.5, 1, "high", t, 2.6, BLUE)
    number_line(ax, 3.0, r"$P$", 0, 0.5, 1, "high", t, 3.6, GREEN)
    a = ramp(t, 7.4, 8.4)
    text(ax, 8, 1.6, "→  one inequality between whole numbers", 26, alpha=a)
    text(ax, 8, 0.85, r"$a_0 \geq 414\ \mu\mathrm{as}\qquad \varpi \leq 1174\ \mu\mathrm{as}\qquad P \leq 91662366\ \mu\mathrm{d}$",
         24, YELLOW, alpha=ramp(t, 8.6, 9.6))


def s_lean(ax, t):
    text(ax, 8, 8.1, "Lean 4 decides it", 32, alpha=ramp(t, 0.2, 1.0))
    code = ["theorem s1435385118365916672 :",
            "    massFnGtA0 { a0Lo := 414, plxHi := 1174,",
            "                 periodHi := 91662366 } 407 1000 = true := by",
            "  decide"]
    full = "\n".join(code)
    n = int(len(full) * ramp(t, 1.0, 4.2))
    shown = full[:n]
    box_a = ramp(t, 0.6, 1.2)
    ax.add_patch(FancyBboxPatch((1.6, 4.2), 12.8, 2.9, boxstyle="round,pad=0.12", fc="#17171f", ec=GREY,
                                lw=1.2, alpha=box_a))
    ax.text(1.95, 6.8, shown, fontsize=21, color=WHITE, family="Latin Modern Mono", va="top", ha="left",
            linespacing=1.55, alpha=box_a)
    ok = ramp(t, 4.6, 5.3)
    for y, msg, al in ((3.4, "kernel accepts, using no axioms beyond Lean's standard three", ok),
                       (2.65, "an independent Python check agrees", ramp(t, 5.6, 6.3))):
        text(ax, 2.6, y, "\u2713", 26, GREEN, alpha=al, family="DejaVu Sans", ha="left")
        text(ax, 3.2, y, msg, 25, GREEN, alpha=al, ha="left")
    text(ax, 8, 1.4, r"proved once, over the real numbers:  integer inequality  $\Rightarrow$  physical statement",
         22, GREY, alpha=ramp(t, 6.8, 7.8))


def s_results(ax, t):
    text(ax, 8, 8.1, "ESA's 26 named black holes", 32, alpha=ramp(t, 0.2, 1.0))
    text(ax, 8, 7.35, r"certified heavier than $3\,M_\odot$ at $3\sigma$, by at least one method", 24, GREY,
         alpha=ramp(t, 0.8, 1.6))
    fail = {5, 13, 23}
    k = 0
    for row in range(3):
        for col in range(9):
            i = row * 9 + col + 1
            if i > 26:
                continue
            x, y = 2.6 + col * 1.35, 5.6 - row * 1.45
            appear = ramp(t, 1.4 + 0.07 * i, 1.8 + 0.07 * i)
            judged = ramp(t, 4.0 + 0.09 * i, 4.4 + 0.09 * i)
            col_ = GREY if judged < 0.5 else (GREY if i in fail else GREEN)
            ax.add_patch(Circle((x, y), 0.42, fc=BG, ec=col_, lw=2.4, alpha=appear))
            if judged > 0.5 and i not in fail:
                ax.add_patch(Circle((x, y), 0.42, fc=GREEN, alpha=0.18 * appear, lw=0))
            text(ax, x, y, f"BH{i}", 15, WHITE if i not in fail or judged < 0.5 else GREY, alpha=appear)
            if judged > 0.5 and i not in fail:
                k += 1
    text(ax, 8, 1.55, f"{k} / 26", 44, GREEN, alpha=ramp(t, 4.0, 4.4), weight="bold")
    text(ax, 8, 0.7, "a confirmation, by a different method, with every assumption written down", 21, GREY,
         alpha=ramp(t, 7.6, 8.4))


def s_ellipse(ax, t):
    text(ax, 8, 8.15, "The most useful mistake", 32, alpha=ramp(t, 0.2, 1.0))
    cx, cy, s = 4.6, 4.2, 0.62
    a = ramp(t, 0.8, 1.6)
    # Gaussian cloud
    rng = np.random.default_rng(1)
    pts = rng.standard_normal((900, 2))
    ax.scatter(cx + s * pts[:, 0], cy + s * pts[:, 1], s=3, c=WHITE, alpha=0.35 * a, lw=0)
    ax.add_patch(Rectangle((cx - 3 * s, cy - 3 * s), 6 * s, 6 * s, fill=False, ec=BLUE, lw=2.4, alpha=a))
    text(ax, cx, cy - 3 * s - 0.4, r"box: each parameter within $3\sigma$", 19, BLUE, alpha=a)
    e = ramp(t, 2.2, 3.0)
    ax.add_patch(Circle((cx, cy), 3 * s, fill=False, ec=YELLOW, lw=2.4, alpha=e))
    grow = ramp(t, 8.0, 9.4)
    if grow > 0:
        ax.add_patch(Circle((cx, cy), 3 * s * (1 + 0.1467 * grow), fill=False, ec=GREEN, lw=2.4, ls="--"))
        text(ax, cx, cy + 3 * s + 0.75, r"ellipse grown to $k = 3.44$: same 99.2%", 19, GREEN, alpha=grow)
    # right panel
    x0 = 9.0
    text(ax, x0, 7.3, "three parameters at once:", 20, GREY, alpha=a, ha="left")
    text(ax, x0, 6.6, r"$3\sigma$ box covers", 22, BLUE, alpha=a, ha="left")
    text(ax, x0 + 4.6, 6.6, "99.2%", 26, BLUE, alpha=a, ha="left")
    text(ax, x0, 5.8, r"$3\sigma$ ellipse covers", 22, YELLOW, alpha=e, ha="left")
    text(ax, x0 + 4.6, 5.8, "97.1%", 26, YELLOW, alpha=e, ha="left")
    # bound bar
    b = ramp(t, 3.6, 4.4)
    yb = 3.6
    xl, xr = 9.0, 15.0

    def X(m):
        return xl + (m - 1.30) / (1.50 - 1.30) * (xr - xl)

    ax.plot([xl, xr], [yb, yb], color=GREY, lw=1.5, alpha=b)
    ax.plot([X(1.44)] * 2, [yb - 0.6, yb + 0.6], color=RED, lw=2, alpha=b)
    text(ax, X(1.44), yb + 0.85, r"$1.44\,M_\odot$", 18, RED, alpha=b)
    text(ax, X(1.44), yb - 0.9, "white-dwarf limit", 15, RED, alpha=b)
    m1 = ramp(t, 4.6, 5.6)
    val = 1.38 + (1.45 - 1.38) * m1
    if b > 0:
        ax.plot([X(val)], [yb], "o", ms=12, color=YELLOW, alpha=b, zorder=6)
        text(ax, X(val) + 0.15, yb + 0.42, f"{val:.2f}", 17, YELLOW, alpha=b, ha="left")
    text(ax, 12.0, 1.9, "with correlations: crosses the limit?", 21, WHITE, alpha=ramp(t, 5.2, 6.0))
    m2 = ramp(t, 9.6, 10.6)
    if m2 > 0:
        v2 = 1.45 - 0.03 * m2
        ax.plot([X(v2)], [yb], "o", ms=12, color=GREEN, zorder=7)
        text(ax, X(v2) - 0.15, yb - 0.42, f"{v2:.2f}", 17, GREEN, alpha=m2, ha="right")
        text(ax, 12.0, 1.2, r"same confidence ($k = 3.44$): $1.42$. Below.", 22, GREEN, alpha=m2)


def s_funnel(ax, t):
    text(ax, 8, 8.15, "Searching below the black holes", 32, alpha=ramp(t, 0.2, 1.0))
    stages = [(729, r"dark-companion orbits, $M_2 > 1.4\,M_\odot$"), (77, "proved: not one or two ordinary stars"),
              (35, "outside ESA's black-hole table"), (7, "pass orbit-quality cuts"), (3, "survive vetting")]
    for i, (n, lab) in enumerate(stages):
        a = ramp(t, 1.0 + 0.9 * i, 1.7 + 0.9 * i)
        y = 6.9 - i * 1.0
        wbar = 0.5 + 5.0 * math.log10(n + 1) / math.log10(730)
        ax.add_patch(Rectangle((1.2, y - 0.32), wbar * a, 0.64, color=BLUE, alpha=0.85, lw=0))
        text(ax, 1.2 + wbar * a + 0.25, y, f"{n}", 24, BLUE, alpha=a, ha="left", weight="bold")
        text(ax, 8.0, y, lab, 22, WHITE, alpha=a, ha="left")
    text(ax, 8, 1.75, "one of the three was already published in 2022: check the literature first", 21, GREY,
         alpha=ramp(t, 5.8, 6.6))
    text(ax, 8, 0.85, r"a stricter, correlation-aware pass leaves one open candidate: a K dwarf with a 91-day orbit",
         21, YELLOW, alpha=ramp(t, 7.2, 8.0))


def s_close(ax, t):
    text(ax, 8, 5.7, "The proof makes the “then” airtight.", 34, alpha=ramp(t, 0.3, 1.3))
    text(ax, 8, 4.7, "All the doubt lives in the “if”.", 34, YELLOW, alpha=ramp(t, 1.6, 2.6))
    text(ax, 8, 3.2, r"if the catalogue orbit is real  $\Rightarrow$  the companion is heavier than $T$", 24, GREY,
         alpha=ramp(t, 2.8, 3.8))
    text(ax, 8, 1.6, "github.com/naruto-raj/verified-cosmos", 24, BLUE, alpha=ramp(t, 4.0, 5.0),
         family="Latin Modern Mono")
    fade = ramp(t, 7.0, 8.0)
    if fade > 0:
        ax.add_patch(Rectangle((0, 0), 16, 9, color=BG, alpha=fade, zorder=10))


SCENES = [("01_title", s_title, 6.0), ("02_wobble", s_wobble, 11.5), ("03_worst", s_worst, 11.0),
          ("04_lean", s_lean, 9.0), ("05_results", s_results, 9.5), ("06_ellipse", s_ellipse, 12.5),
          ("07_funnel", s_funnel, 9.5), ("08_close", s_close, 8.0)]


def frame(fn, t):
    fig, ax = fig_ax()
    fn(ax, t)
    # fade in/out at scene edges handled by the caller
    fig.canvas.draw()
    img = np.asarray(fig.canvas.buffer_rgba())[:, :, :3].copy()
    plt.close(fig)
    return img


def render(name, fn, dur, out_dir="scenes"):
    import os
    os.makedirs(out_dir, exist_ok=True)
    tmp, final = f"{out_dir}/{name}.tmp.mp4", f"{out_dir}/{name}.mp4"
    p = subprocess.Popen(["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24",
                          "-s", f"{W}x{H}", "-r", str(FPS), "-i", "-", "-c:v", "libx264", "-preset", "veryfast",
                          "-crf", "18", "-pix_fmt", "yuv420p", tmp], stdin=subprocess.PIPE)
    n = int(round(dur * FPS))
    for i in range(n):
        t = i / FPS
        img = frame(fn, t)
        fin, fout = ramp(t, 0, 0.35), 1 - ramp(t, dur - 0.35, dur)
        img = (img.astype(np.float32) * min(fin, fout) + np.array([14, 14, 18]) * (1 - min(fin, fout))).astype(np.uint8)
        p.stdin.write(img.tobytes())
    p.stdin.close()
    if p.wait() == 0:
        os.replace(tmp, final)
    return final


def still(name, t, path):
    fn = dict((s[0], s[1]) for s in SCENES)[name]
    plt.imsave(path, frame(fn, t))


if __name__ == "__main__":
    if sys.argv[1] == "still":
        still(sys.argv[2], float(sys.argv[3]), sys.argv[4])
    else:
        for name, fn, dur in SCENES:
            if len(sys.argv) > 2 and name not in sys.argv[2:]:
                continue
            print(render(name, fn, dur), flush=True)
