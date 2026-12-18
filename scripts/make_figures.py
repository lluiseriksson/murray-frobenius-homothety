#!/usr/bin/env python3
"""
Generate publication-grade figures for the resolution of Murray's Conjecture 16
using exact rational / mpmath values (no floating-point approximations in data).
"""

import os
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

mp.mp.dps = 50
OUT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "paper", "figures"))
os.makedirs(OUT_DIR, exist_ok=True)


def make_fig1_dichotomy():
    """Figure 1: Complete validity phase diagram across (algebra class, order n, characteristic p)."""
    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.4), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # Left panel: Local Frobenius algebras (char p vs Nakayama order n)
    ax = axes[0]
    chars = [0, 2, 3, 5, 7, 11]
    orders = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    for yi, p in enumerate(chars):
        for xi, n in enumerate(orders):
            if p == 0:
                ok = True
                lbl = "T"
                col = "#1b7837"
                tcol = "white"
            elif p == 2:
                ok = False
                lbl = "F2"
                col = "#b2182b"
                tcol = "white"
            elif (2 * n) % p == 0:
                ok = False
                lbl = "Fp"
                col = "#d6604d"
                tcol = "white"
            else:
                ok = True
                lbl = "T"
                col = "#1b7837"
                tcol = "white"
            rect = mpatches.FancyBboxPatch(
                (xi - 0.42, yi - 0.38), 0.84, 0.76,
                boxstyle="round,pad=0.04,rounding_size=0.10",
                facecolor=col, edgecolor="white", linewidth=1.2
            )
            ax.add_patch(rect)
            ax.text(xi, yi, lbl, ha="center", va="center", color=tcol, fontsize=8.5, fontweight="bold")
    ax.set_xlim(-0.6, len(orders) - 0.4)
    ax.set_ylim(-0.6, len(chars) - 0.4)
    ax.set_xticks(range(len(orders)))
    ax.set_xticklabels([str(n) for n in orders], fontsize=9)
    ax.set_yticks(range(len(chars)))
    ax.set_yticklabels([f"char = {p}" for p in chars], fontsize=9)
    ax.set_xlabel("Exact Nakayama order $n = \\mathrm{ord}(\\sigma)$", fontsize=10)
    ax.set_title("(a) Local Frobenius algebras ($R/\\mathfrak{m} \\cong k$): holds iff $\\mathrm{char}(k) \\nmid 2n$", fontsize=10, pad=10)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    leg_patches = [
        mpatches.Patch(color="#1b7837", label="T: True (Thm. 3.3, $V = SW^{-1}$)"),
        mpatches.Patch(color="#b2182b", label="F2: False, char 2 alt. obst. (Thm. 4.4a)"),
        mpatches.Patch(color="#d6604d", label="Fp: False, rank jump $+4$ (Thm. 4.4b)"),
    ]
    ax.legend(handles=leg_patches, loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=False, fontsize=8.5)

    # Right panel: Non-local Frobenius / Hopf algebras trace gap |Tr(sigma') - Tr(sigma)|
    ax2 = axes[1]
    ns = [2, 3, 4, 5, 6]
    # Exact gaps: Q_n has dim 4n+2 and Tr(sigma)=2n+2 => gap = 2n
    # A_6(omega) has dim 6 and Tr(sigma) = 4 + 2 cos(2*pi/n) => gap = 2(1 - cos(2*pi/n))
    # H_n(omega) has dim n^3 and Tr(sigma) = 0 => gap = n^3 (normalized by dim: 1.0)
    gap_qn = [float(mp.mpf(2 * n) / mp.mpf(4 * n + 2)) for n in ns]
    gap_a6 = [float((2 - 2 * mp.cos(2 * mp.pi / n)) / 6) for n in ns]
    gap_hn = [1.0 for _ in ns]

    ax2.plot(ns, gap_hn, "o-", color="#2166ac", linewidth=2.0, markersize=6, label="$H_n(\\omega)$ Hopf over $\\mathbb{C}$ ($\\dim = n^3$): gap $= 1$")
    ax2.plot(ns, gap_qn, "s-", color="#762a83", linewidth=2.0, markersize=6, label="$Q_n(\\mathbb{C})$ ($\\dim = 4n{+}2$): $\\frac{n}{2n+1}$")
    ax2.plot(ns, gap_a6, "^-", color="#e08214", linewidth=2.0, markersize=6, label="$A_6(\\omega)$ over $\\mathbb{C}$ ($\\dim = 6$): $\\frac{1 - \\cos(2\\pi/n)}{3}$")
    ax2.axhline(0, color="gray", linestyle="--", linewidth=0.9)
    ax2.set_xticks(ns)
    ax2.set_ylim(-0.05, 1.12)
    ax2.set_xlabel("Exact Nakayama order $n = \\mathrm{ord}(\\sigma)$", fontsize=10)
    ax2.set_ylabel("Normalized trace gap over $\\mathbb{C}$: $|\\mathrm{Tr}(\\sigma') - \\mathrm{Tr}(\\sigma)| / \\dim R$", fontsize=9.2)
    ax2.set_title("(b) Non-local counterexamples over $\\mathbb{C}$ (Thm. 5.1): $N_\\sigma(u) = 1$, $\\sigma' = \\mathrm{Id}$", fontsize=9.8, pad=10)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=False, fontsize=8.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    plt.tight_layout()
    plt.subplots_adjust(bottom=0.28)
    out = os.path.join(OUT_DIR, "fig1_dichotomy.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2_pipeline():
    """Figure 2: Constructive homothety architecture V = S W^{-1} in Theorem 1."""
    fig, ax = plt.subplots(figsize=(10.5, 3.0))
    ax.axis("off")

    boxes = [
        (0.02, 0.30, 0.17, 0.45, "#e8f4f8", "#2166ac",
         "Input\n$u = \\alpha \\tilde{u}$\n$N_\\sigma(u) \\in Z(R)$\n$\\mathrm{char}(k) \\nmid 2n$"),
        (0.22, 0.30, 0.18, 0.45, "#eef7ee", "#1b7837",
         "Stage 1: Maschke\n$W = \\frac{1}{n}\\sum_{j=0}^{n-1}(\\sigma')^j\\sigma^{-j}$\n$\\sigma' W = W\\sigma$\n$W, W^t \\in \\mathcal{U}$"),
        (0.43, 0.30, 0.17, 0.45, "#fef6e7", "#d95f02",
         "Stage 2: Pullback\n$T = W^t \\rho_{\\tilde{u}} W$\n$T^t = T$ (self-adj.)\n$N = T - \\mathrm{Id},\\ N^L = 0$"),
        (0.63, 0.30, 0.18, 0.45, "#f3eef8", "#7570b3",
         "Stage 3: Catalan $\\sqrt{T}$\n$S = \\sum_{r=0}^{L-1} c_r N^r$\n$c_r \\in \\mathbb{Z}[1/2]$\n$S^t = S,\\ S^2 = T$"),
        (0.84, 0.30, 0.15, 0.45, "#e8f8ee", "#006837",
         "Output\n$V = S W^{-1} \\in \\mathcal{U}$\n$\\rho_u = \\alpha V^t V$\n$B'(r,s) = \\alpha B(Vr,Vs)$"),
    ]
    for x, y, w, h, fc, ec, txt in boxes:
        rect = mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.015,rounding_size=0.03",
            facecolor=fc, edgecolor=ec, linewidth=1.6
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h / 2, txt, ha="center", va="center", fontsize=8.5, linespacing=1.35)

    for x0, x1 in [(0.195, 0.215), (0.405, 0.425), (0.605, 0.625), (0.815, 0.835)]:
        ax.annotate("", xy=(x1, 0.525), xytext=(x0, 0.525),
                    arrowprops=dict(arrowstyle="-|>", color="#333333", lw=1.6))

    ax.text(0.50, 0.90, "Constructive Unipotent Homothety Pipeline over Arbitrary Fields $k$ with $\\mathrm{char}(k) \\nmid 2n$ (Theorem 3.3)",
            ha="center", va="center", fontsize=10.5, fontweight="bold")
    ax.text(0.50, 0.10, "Uses $\\mathrm{char}(k) \\nmid n$ in Stage 1 (fails at odd $p \\mid n$, Thm. 4.4b) and $\\mathrm{char}(k) \\neq 2$ in Stage 3 (fails at char 2, Thm. 4.4a); locality supplies $R = k \\cdot 1 \\oplus \\mathfrak{m}$ and nilpotent $\\mathfrak{m}$-filtration (Thm. 5.1).",
            ha="center", va="center", fontsize=8.0, color="#444444")

    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    out = os.path.join(OUT_DIR, "fig2_pipeline.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1_dichotomy()
    make_fig2_pipeline()
