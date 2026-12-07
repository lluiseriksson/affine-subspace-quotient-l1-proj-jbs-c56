#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for Cycle 56 (ARR-2026-1J5K8WQYFH8B49BC).
Outputs: figures/fig_quotient_l1_proj_jbs_c56.pdf and figures/fig_quotient_l1_proj_jbs_c56.png (300 DPI).
"""
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.4,
    "axes.titlesize": 9.6,
    "axes.labelsize": 9.0,
    "xtick.labelsize": 8.1,
    "ytick.labelsize": 8.1,
    "legend.fontsize": 7.1,
    "axes.linewidth": 0.8,
})

OUT = pathlib.Path("figures")
OUT.mkdir(exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.55), dpi=300)
fig.subplots_adjust(left=0.052, right=0.985, top=0.84, bottom=0.17, wspace=0.28)

# ----------------------------------------------------------------------------
# Panel (a): Quotient-Projection L^1 Stability Surge on F_3^n & AG(d+1,3) Cliffs
# ----------------------------------------------------------------------------
ax = axes[0]
cats = [
    r"$\mathbb{F}_3^n\ \eta_0$" + "\n" + r"($d=2$)",
    r"$\mathbb{F}_3^n\ \eta_0$" + "\n" + r"($d \geq 3$)",
    r"$\mathrm{AG}(d{+}1,3)$" + "\n" + r"free $k=6$",
    r"$\mathrm{AG}(d{+}1,3)$" + "\n" + r"free $k=7$",
    r"$\mathrm{AG}(d{+}1,3)$" + "\n" + r"has $k=7$",
]
c55_v = [0.157, 0.108, 13/60, 2/9, 29/120]
c56_v = [0.206, 0.193, 3/8, 17/40, 47/120]
gains = ["+31.2%", "+78.7%", "+73.1%", "+91.3%", "+62.1%"]

x = np.arange(len(cats))
w = 0.36
ax.bar(x - w/2, c55_v, width=w, color="#8fa8bf", edgecolor="#2b3a4a", linewidth=0.7, label="Cycle 55")
ax.bar(x + w/2, c56_v, width=w, color="#1f4e79", edgecolor="#1a1a1a", linewidth=0.8, label="Cycle 56 (new)")

for i, (val, g) in enumerate(zip(c56_v, gains)):
    if i == 0:
        ax.text(i + w/2, 0.231, g, ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#1a1a1a", zorder=6)
    elif i == 1:
        ax.text(i + w/2, val + 0.004, g, ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#1a1a1a", zorder=6)
    else:
        ax.text(i + w/2, val + 0.012, g, ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#1a1a1a", zorder=6)

ax.axhline(2/9, color="#b22222", linestyle=":", linewidth=1.1, zorder=2, label=r"$\mathbb{F}_3^n$ ceiling $\eta_0 < 2/9$")
ax.set_xticks(x)
ax.set_xticklabels(cats, fontsize=7.6)
ax.set_ylim(0.0, 0.54)
ax.set_ylabel(r"Stability $\eta_0$ / exact cliff drop")
ax.set_title(r"(a) Quotient $L^1$ basin & $\mathrm{AG}(d{+}1,3)$ leaps")
ax.grid(True, axis="y", linestyle=":", alpha=0.45)
ax.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=7.0)

# ----------------------------------------------------------------------------
# Panel (b): All 5 Open {3, 4, 5} Regimes Surge Again (Cycle 55 -> Cycle 56)
# ----------------------------------------------------------------------------
ax = axes[1]
labels = [r"$q=3$" + "\n" + r"$d=2$", r"$q=3$" + "\n" + r"$d \geq 3$",
          r"$q=4$" + "\n" + r"$d=2$", r"$q=4$" + "\n" + r"$d \geq 3$",
          r"$q=5$" + "\n" + r"$d \geq 3$"]
prior_vals = [3/8, 1/4, 4/15, 1/3, 13/19]
c56_vals = [3/7, 11/40, 13/48, 9/26, 31/40]
exact_caps = [2/3, 210/243, 3/4, 237/256, 596/625]

x = np.arange(len(labels))
ax.bar(x - w/2, prior_vals, width=w, color="#8fa8bf", edgecolor="#2b3a4a", linewidth=0.7, label="Cycle 55")
ax.bar(x + w/2, c56_vals, width=w, color="#1f4e79", edgecolor="#1a1a1a", linewidth=0.8, label="Cycle 56 (new)")

for idx, cap in enumerate(exact_caps):
    ax.plot([idx - 0.38, idx + 0.38], [cap, cap], color="#444444", linestyle="--", linewidth=1.0,
            label=r"$c_q(d_0, 0)$ exact gap" if idx == 0 else None)

ax.axhline(13/48, color="#b22222", linestyle=":", linewidth=1.2, label=r"Universal $13/48$ barrier")

tags = [r"$\mathbf{3/7}$" + "\n(+14.3%)", r"$\mathbf{11/40}$" + "\n(+10.0%)", r"$\mathbf{13/48}$" + "\n(+1.6%)",
        r"$\mathbf{9/26}$" + "\n(+3.8%)", r"$\mathbf{31/40}$" + "\n(+13.3%)"]
for idx, (val, tag) in enumerate(zip(c56_vals, tags)):
    ax.text(idx + w/2, val + 0.018, tag, ha="center", va="bottom", fontsize=6.7, color="#1a1a1a")

ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylim(0.0, 1.24)
ax.set_ylabel(r"Normalized gap $q^2 \left(\frac{q-1}{q} - \lambda^*_q(d,1)\right)$")
ax.set_title(r"(b) All 5 open $\{3,4,5\}$ regimes surge again")
ax.grid(True, axis="y", linestyle=":", alpha=0.45)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.7, columnspacing=0.6)

# ----------------------------------------------------------------------------
# Panel (c): Universal Progression C48 -> C56 (Breaking 1/4 -> 13/48!)
# ----------------------------------------------------------------------------
ax = axes[2]
cycles = ["C48", "C49", "C50", "C52", "C53", "C54", "C55", "C56"]
univ = [1/19, 1/12, 1/9, 1/7, 1/6, 7/40, 1/4, 13/48]
fracs = [r"$1/19$", r"$1/12$", r"$1/9$", r"$1/7$", r"$1/6$", r"$7/40$", r"$1/4$", r"$\mathbf{13/48}$"]

cx = np.arange(len(cycles))
ax.axhline(0.25, color="#666666", linestyle=":", linewidth=1.0, label=r"$1/(4 q^2)$ quarter-barrier (C55)")
ax.axhline(13/48, color="#b22222", linestyle="--", linewidth=1.2, label=r"$13/(48 q^2)$ universal (C56!)")
ax.plot(cx, univ, "-o", color="#d95f02", linewidth=2.1, markersize=6.0, markerfacecolor="#ffffff", markeredgewidth=1.8,
        label=r"Universal ($\forall q \geq 3, d \geq 2$)")
ax.fill_between(cx, 0, univ, color="#d95f02", alpha=0.10)

for i, (u, ft) in enumerate(zip(univ, fracs)):
    if i == 5:
        ax.text(i + 0.05, u - 0.013, ft, ha="center", va="top", fontsize=7.5, color="#333333")
    elif i == 6:
        ax.text(i + 0.04, u - 0.013, ft, ha="center", va="top", fontsize=7.6, color="#333333")
    else:
        dy = 0.009 if i < len(univ) - 1 else 0.011
        ax.text(i, u + dy, ft, ha="center", va="bottom", fontsize=7.6,
                color="#b34700" if i == len(univ) - 1 else "#333333")

inset_text = (
    "Cycle 56 universal hierarchy:\n"
    r"$\bullet\ \forall q \geq 3, d \geq 2:\ 13/(48 q^2)$" + "\n"
    r"$\bullet\ \forall q \geq 3, d \geq 3:\ 11/(40 q^2)$" + "\n"
    r"$\bullet\ \forall q \geq 4, d \geq 3:\ 9/(26 q^2)$" + "\n"
    r"$\bullet\ \forall q \geq 5, d \geq 2:\ 31/(40 q^2)\ (> 3/4)$"
)
ax.text(0.04, 0.96, inset_text, transform=ax.transAxes, ha="left", va="top",
        fontsize=6.9, bbox=dict(boxstyle="round,pad=0.35", facecolor="#f7f9fc", edgecolor="#4a6b8a", linewidth=0.8))

ax.set_xticks(cx)
ax.set_xticklabels(cycles, fontsize=7.8)
ax.set_xlim(-0.4, 7.55)
ax.set_ylim(0.0, 0.37)
ax.set_xlabel("Verified AIRR release cycle")
ax.set_ylabel(r"Universal constant $c$ in $\frac{q-1}{q} - \frac{c}{q^2}$")
ax.set_title(r"(c) Universal bound climbs $+8.3\%$ to $13/(48 q^2)$")
ax.grid(True, linestyle=":", alpha=0.45)
ax.legend(loc="lower right", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.7)

fig.suptitle(
    r"$\mathbf{Cycle\ 56:\ Quotient\text{-}Projection\ }L^1\mathbf{\ Stability,\ Projected\ 3D/4D\ JBS,\ AG}(d{+}1,3)\mathbf{\ Cliffs,\ 31/(40 q^2)\ for\ }q\geq 5\mathbf{,\ and\ Universal\ }13/(48 q^2)$",
    fontsize=10.0, y=0.965
)

fig.savefig(OUT / "fig_quotient_l1_proj_jbs_c56.pdf", bbox_inches="tight")
fig.savefig(OUT / "fig_quotient_l1_proj_jbs_c56.png", dpi=300, bbox_inches="tight")
print("Generated figures/fig_quotient_l1_proj_jbs_c56.pdf and figures/fig_quotient_l1_proj_jbs_c56.png")
