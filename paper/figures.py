"""Two network examples for the paper. Edges and labels are diagrammatic."""

from pathlib import Path
from math import sin, cos, pi
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from itertools import combinations

plt.rcParams.update({"svg.hashsalt": "pc621", "font.family": "DejaVu Sans"})
blue = "#183e61"
teal = "#006c64"
red = "#b13f24"
gray = "#718698"
light = "#cad9e0"


def edge(ax, pts, i, j, col=gray, lw=1.7):
    a, b = pts[i], pts[j]
    ax.plot(
        [a[0], b[0]],
        [a[1], b[1]],
        lw=lw,
        color=col,
        zorder=2,
        solid_capstyle="round",
        linestyle="--" if col == red else "-",
    )


def nodes(ax, pts, nums=False, size=82):
    for i, (x, y) in enumerate(pts):
        ax.scatter(
            x, y, facecolor="white", edgecolor=blue, s=size, linewidth=1.4, zorder=3
        )
        if nums:
            ax.text(
                1.25 * x,
                1.22 * y,
                str(i),
                ha="center",
                va="center",
                fontsize=10,
                color=blue,
                weight="bold",
            )


def setup(ax):
    ax.axis("off")
    ax.set_aspect("equal")


fig, axs = plt.subplots(
    1, 2, figsize=(7.15, 2.00), gridspec_kw={"width_ratios": [1.6, 1]}
)
ax = axs[0]
setup(ax)
P = [(-2, 0), (-1, 0), (0.65, 0), (2, 0), (-0.25, 1.02), (-0.25, -1.02)]
edge(ax, P, 0, 1, teal, 2.8)
edge(ax, P, 2, 3, red, 2.8)
for i in (1, 2):
    for j in (4, 5):
        edge(ax, P, i, j)
edge(ax, P, 0, 5, light, 1.35)
edge(ax, P, 3, 5, light, 1.35)
K = [P[1], (-0.78, 0.42), (0.40, 0.42), P[2], (-0.18, -0.48)]
for a, b in combinations(range(5), 2):
    edge(ax, K, a, b, blue, 1.1)
nodes(ax, K, size=41)
nodes(ax, P)
ax.text(-1.55, 0.23, "F", ha="center", color=teal, fontsize=11, weight="bold")
ax.text(1.36, 0.23, "G", ha="center", color=red, fontsize=11, weight="bold")
ax.text(0.37, 0.83, "K₅", ha="left", va="center", color=blue, fontsize=10)
ax.set(xlim=(-2.20, 2.20), ylim=(-1.31, 1.31))
ax = axs[1]
setup(ax)
P = [(cos(pi / 2 - 2 * i * pi / 5), sin(pi / 2 - 2 * i * pi / 5)) for i in range(5)]
for i in range(5):
    edge(ax, P, i, (i + 1) % 5, teal if i % 2 == 0 else red, 2.8)
for j in (2, 3):
    edge(ax, P, 0, j, gray)
nodes(ax, P, True)
ax.set(xlim=(-1.4, 1.4), ylim=(-1.22, 1.4))
fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99, wspace=0.04)
fig.savefig(Path(__file__).with_name("graphs.svg"), metadata={"Date": None})
