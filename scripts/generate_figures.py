#!/usr/bin/env python3
r"""Layer 4: 300-DPI STIX Publication Figures for Discovery Cycle #33."""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.4,
    "axes.titlesize": 10.9,
    "axes.labelsize": 10.2,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 9.3,
    "ytick.labelsize": 9.3,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def solve_cond(k: float, d: float) -> tuple[float, float]:
    a4 = 2.0 * d * (d - 1.0)
    a3 = -2.0 * d * (d * k - d - 2.0 * k + 1.0)
    a1 = -k * (k - 1.0) * (d * k - 2.0 * k + 2.0)
    a0 = -(k ** 2) * ((k - 1.0) ** 2)
    roots = [r.real for r in np.roots([a4, a3, 0.0, a1, a0]) if abs(r.imag) < 1e-10 and r.real < 0]
    w = roots[0]
    T = (d * (d - 1.0) * w * w + 2.0 * (d - 1.0) * (k - 1.0) * w + k * (k - 1.0)) / (k * (k - 1.0))
    N2 = (2.0 * d * (d - 1.0) * (w ** 4) + 4.0 * (d - 1.0) * ((k - 1.0) ** 2) * (w ** 2) + (k ** 2) * ((k - 1.0) ** 2)) / ((k ** 2) * ((k - 1.0) ** 2))
    return w, N2 / (T * T)


def d_crit_real(k: int) -> float:
    Jcat = 3.0 if k == 2 else 0.5 * (k * k + 1.0)
    lo, hi = 2.0001, 3.0 * k + 5.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if solve_cond(float(k), mid)[1] > Jcat:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    # Panel (a): Exact Pascal-Pieri spectrum for k=4, r=2 across d=2,3,4,5
    k, r = 4, 2
    B = math.comb(k, r)
    js = np.array([0, 1, 2])
    styles = [("o-", "#2166ac"), ("s--", "#1b7837"), ("^-.", "#d95f02"), ("D:", "#b2182b")]
    for idx, d in enumerate([2, 3, 4, 5]):
        vals = [math.comb(k + d - 1, int(j)) / B for j in js]
        m0 = ((k + d - 1) * math.comb(k - r + d - 2, d - 2) * math.comb(r + d - 2, d - 2)) // (d - 1)
        m1 = ((k + d - 3) * math.comb(k - r - 1 + d - 2, d - 2) * math.comb(r - 1 + d - 2, d - 2)) // (d - 1)
        ax1.plot(js, vals, styles[idx][0], color=styles[idx][1], ms=6.2, lw=2.0,
                 label=rf"$d={d}$ (mults ${m0}, {m1}, 1$)")

    ax1.set_title(r"(a) Universal Pascal–Pieri Spectrum of $P_{\mathrm{Sym}^4(\mathbb{C}^d)}^{T_A}$ ($2\mid 2$ Cut)")
    ax1.set_xlabel(r"Contraction index $j$ (irrep $V_{(2-j,0,\dots,0,-(2-j))}$)")
    ax1.set_ylabel(r"Eigenvalue $\lambda_j = \binom{d+3}{j}/\binom{4}{2}$")
    ax1.set_xticks([0, 1, 2])
    ax1.set_xticklabels([r"$j=0$ ($\ker D$)", r"$j=1$", r"$j=2$ (singlet)"])
    ax1.set_ylim(-0.15, 5.15)
    ax1.grid(ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94)

    # Panel (b): Two-sided sandwich tightening R_ub / R_lb -> 1 as d -> inf
    ds = np.arange(2, 26)
    colors = ["#2166ac", "#1b7837", "#d95f02", "#b2182b"]
    for idx, k_ in enumerate([2, 3, 4, 5]):
        Jcat = 3.0 if k_ == 2 else 0.5 * (k_ * k_ + 1.0)
        ratios = []
        for d_ in ds:
            DK = math.comb(k_ + int(d_) - 1, int(d_) - 1)
            _, Jc = solve_cond(float(k_), float(d_))
            Jbest = max(Jcat, Jc)
            Rlb = 1.0 / (DK * math.sqrt(k_ * k_ - 1.0 / DK))
            Rub = 1.0 / (DK * math.sqrt(Jbest - 1.0 / DK))
            ratios.append(Rub / Rlb)
        ax2.plot(ds, ratios, "o-", color=colors[idx], ms=4.2, lw=1.9, label=rf"$k={k_}$ ($1\mid {k_-1}$)")

    ax2.axhline(math.sqrt(2.0), color="#555555", ls="--", lw=1.3, label=r"Universal ceiling $\sqrt{2}$")
    ax2.axhline(1.0, color="#222222", ls=":", lw=1.2, label=r"Exact saturation $R_{\mathrm{ub}}/R_{\mathrm{lb}} = 1$")
    ax2.set_title(r"(b) Two-Sided Sandwich Tightening $R_{\mathrm{ub}}/R_{\mathrm{lb}} \to 1$ ($1\mid(k-1)$)")
    ax2.set_xlabel(r"Local qudit dimension $d$")
    ax2.set_ylabel(r"Upper-to-lower radius ratio $R_{\mathrm{ub}}/R_{\mathrm{lb}}$")
    ax2.set_xlim(1.5, 25.5)
    ax2.set_ylim(0.96, 1.48)
    ax2.grid(ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, ncol=2, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(OUT / "fig1_pascal_pieri_and_sandwich.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    # Panel (a): k=3 condensate curves J_{3,d}(w) showing escape from ker(B) and beating J_cat=5
    colors = ["#7570b3", "#2166ac", "#1b7837", "#b2182b"]
    for idx, d in enumerate([2, 3, 4, 5]):
        w_star, J_star = solve_cond(3.0, float(d))
        w0 = -2.0 / (d - 1.0)
        ws = np.linspace(w0 * 1.15, -0.05, 400)
        T = (d * (d - 1) * ws * ws + 4 * (d - 1) * ws + 6) / 6.0
        N2 = (2 * d * (d - 1) * (ws ** 4) + 16 * (d - 1) * (ws ** 2) + 36) / 36.0
        Js = N2 / (T * T)
        ax1.plot(ws, Js, color=colors[idx], lw=2.0, label=rf"$d={d}$ ($J_*={J_star:.3f}$)")
        ax1.scatter([w_star], [J_star], color=colors[idx], s=42, zorder=5)
        T0 = (d * (d - 1) * w0 * w0 + 4 * (d - 1) * w0 + 6) / 6.0
        N20 = (2 * d * (d - 1) * (w0 ** 4) + 16 * (d - 1) * (w0 ** 2) + 36) / 36.0
        ax1.scatter([w0], [N20 / (T0 * T0)], color=colors[idx], s=32, marker="x", zorder=5)

    ax1.axhline(5.0, color="#222222", ls="--", lw=1.4, label=r"2-mode cat ceiling $J_{\mathrm{cat}}(3,1) = 5$")
    ax1.set_title(r"(a) Universal Quartic Condensate Peaks at $k=3$ ($\times$: $\ker B$ point $w_0$)")
    ax1.set_xlabel(r"Rational condensate parameter $w = u\sqrt{2}$")
    ax1.set_ylabel(r"Frobenius–trace ratio $J_{3,d}(w)$")
    ax1.set_xlim(-2.25, -0.05)
    ax1.set_ylim(2.2, 6.75)
    ax1.grid(ls=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.4)

    # Panel (b): First-order jump at k=4 (d=2..12): cat 8.5 vs condensate -> 16
    ds = np.arange(2, 16)
    Jc_vals = [solve_cond(4.0, float(d))[1] for d in ds]
    J_env = [max(8.5, v) for v in Jc_vals]

    ax2.plot(ds, Jc_vals, "s--", color="#d95f02", ms=5.4, lw=1.9, label=r"$\mathrm{O}(d-1)$ condensate $J_{\mathrm{cond}}(4, d)$")
    ax2.axhline(8.5, color="#2166ac", ls="-.", lw=1.7, label=r"2-mode cat $J_{\mathrm{cat}}(4, 1) = 8.5$")
    ax2.plot(ds, J_env, "o-", color="#b2182b", ms=4.5, lw=2.2, alpha=0.85, label=r"Best constructive witness $\max(J_{\mathrm{cat}}, J_{\mathrm{cond}})$")
    ax2.axhline(16.0, color="#444444", ls=":", lw=1.3, label=r"Absolute ceiling $k^2 = 16$ ($d \to \infty$)")
    ax2.axvline(4.3736, color="#1b7837", ls=":", lw=1.3)
    ax2.annotate(r"Phase jump at $d_c(4) = 5$" + "\n" + r"$9.033 > 8.5 > 8.144$",
                 xy=(5, 9.033157), xytext=(5.4, 13.3), fontsize=7.9,
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1b7837", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1b7837", lw=0.9))

    ax2.set_title(r"(b) First-Order Witness Transition at $k = 4$ ($1\mid 3$ Cut)")
    ax2.set_xlabel(r"Local qudit dimension $d$")
    ax2.set_ylabel(r"Frobenius–trace functional $J$")
    ax2.set_xticks(ds)
    ax2.set_ylim(5.0, 17.1)
    ax2.grid(ls=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.2)

    fig.tight_layout()
    fig.savefig(OUT / "fig2_quartic_condensate_and_k4_jump.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    # Panel (a): (k, d) Phase Diagram with Silver Ratio critical curve
    ks = np.arange(2, 21)
    dc_stars = np.array([d_crit_real(int(k)) for k in ks])
    dc_ints = np.ceil(dc_stars)
    sr = 1.0 + math.sqrt(2.0)
    b_c = -(5.0 + 3.0 * math.sqrt(2.0))
    asymp = sr * ks + b_c

    ax1.fill_between(ks, dc_stars, 46, color="#fddbc7", alpha=0.50, label=r"$\mathrm{O}(d-1)$ Condensate phase (rank $d$, $J_{\mathrm{cond}} > J_{\mathrm{cat}}$)")
    ax1.fill_between(ks, 2, dc_stars, color="#d1e5f0", alpha=0.55, label=r"2-Mode Cat phase (rank $2$, $J_{\mathrm{cat}} = \frac{k^2+1}{2}$)")
    ax1.plot(ks, dc_stars, "-", color="#b2182b", lw=2.2, label=r"Exact critical curve $d_c^*(k)$")
    ax1.step(ks, dc_ints, where="mid", color="#222222", lw=1.3, ls="-", label=r"Integer boundary $d_c(k) = \lceil d_c^*(k) \rceil$")
    ax1.plot(ks[3:], asymp[3:], "--", color="#1b7837", lw=1.8, label=r"Asymptote $(1+\sqrt{2})k - (5+3\sqrt{2})$")

    ax1.annotate(r"Silver Ratio slope" + "\n" + r"$\delta_S = 1 + \sqrt{2} \approx 2.4142$",
                 xy=(14, dc_stars[12]), xytext=(12.2, 10.5), fontsize=7.9,
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#b2182b", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#b2182b", lw=0.9))

    ax1.set_title(r"(a) $(k, d)$ Phase Diagram of Bosonic $1\mid(k-1)$ PPT Witnesses")
    ax1.set_xlabel(r"Number of bosonic particles $k$")
    ax1.set_ylabel(r"Local mode dimension $d$")
    ax1.set_xlim(2, 20)
    ax1.set_ylim(2, 46)
    ax1.grid(ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.1)

    # Panel (b): Convergence of subleading shift d_c^*(k) - (1+sqrt(2))k -> -(5+3*sqrt(2))
    ks_log = np.array([10, 20, 40, 80, 150, 300, 600, 1200, 2500])
    shifts = np.array([d_crit_real(int(k)) - sr * k for k in ks_log])

    ax2.semilogx(ks_log, shifts, "o-", color="#2166ac", ms=5.8, lw=2.0,
                 label=r"Exact shift $d_c^*(k) - (1+\sqrt{2})\,k$")
    ax2.axhline(b_c, color="#b2182b", ls="--", lw=1.6,
                label=r"Exact limit $-(5 + 3\sqrt{2}) \approx -9.24264$")
    ax2.annotate(rf"$k=2500$: ${shifts[-1]:.4f}$" + "\n" + r"Gap $= O(k^{-1})$",
                 xy=(2500, shifts[-1]), xytext=(160, -8.35), fontsize=7.9,
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#2166ac", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#2166ac", lw=0.9))

    ax2.set_title(r"(b) Exact Subleading Silver-Ratio Shift $-(5 + 3\sqrt{2})$")
    ax2.set_xlabel(r"Number of bosonic particles $k$ (log scale)")
    ax2.set_ylabel(r"Residual $d_c^*(k) - (1+\sqrt{2})\,k$")
    ax2.set_ylim(-9.48, -7.05)
    ax2.grid(ls=":", alpha=0.45, which="both")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(OUT / "fig3_silver_ratio_phase_diagram.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print(f"Generated 3 300-DPI STIX figures in {OUT}")
