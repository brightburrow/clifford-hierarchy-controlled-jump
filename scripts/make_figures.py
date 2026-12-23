#!/usr/bin/env python3
"""
Generate publication-quality figures (300 DPI PNG + vector PDF) for:
  "Sharp Controlled-Jump Phase Transition and Linear Pauli Periodicity
   in the Qubit Clifford Hierarchy"
"""

import math
import os
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 11,
        "axes.titlesize": 11.5,
        "legend.fontsize": 9.2,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "axes.linewidth": 0.9,
        "savefig.dpi": 300,
    }
)


def compute_nM(M: int) -> tuple[int, int, int]:
    r = 3
    while (1 << (r - 2)) < M - r + 1:
        r += 1
    Q = 1 << (r - 2)
    t_Y = Q - (M - r) - 1
    extra_d = 1 if t_Y >= 1 else 0
    n_M = 2 + (2 * Q + extra_d) + 5 * (M - r)
    K_M = Q + 2 * (M - r)
    return n_M, K_M, r


def make_fig1_phase_diagram(out_dir: str) -> None:
    fig, ax = plt.subplots(figsize=(7.2, 4.4))

    ks = [2, 3, 4, 5, 6]
    ms = [0, 1, 2, 3, 4, 5]

    # Colors:
    c_known_bnd = "#DCEAF7"  # Soft steel blue (known bounded: m=0, k=2)
    c_new_bnd = "#C6EFE0"  # Soft emerald (NEW exact collapse: m=1, k>=3)
    c_unbnd = "#F9D6D2"  # Soft crimson (NEW unbounded: k>=3, m>=2)

    for ri, k in enumerate(ks):
        for ci, m in enumerate(ms):
            if m == 0:
                color = c_known_bnd
                txt = "$L = 2$"
                sub = "(Prop. 2)"
                tcol = "#1B3B5F"
            elif k == 2:
                color = c_known_bnd
                txt = f"$L = {m + 2}$"
                sub = "(XW26 Thm. 3)"
                tcol = "#1B3B5F"
            elif m == 1:
                color = c_new_bnd
                txt = f"$L = {k + 1}$"
                sub = "(Thm. 1: $k+1$)"
                tcol = "#0E5A43"
            else:
                color = c_unbnd
                txt = r"$\infty$"
                sub = "Unbounded in $n$"
                tcol = "#8C1D18"

            rect = patches.Rectangle(
                (ci, ri), 1.0, 1.0, facecolor=color, edgecolor="#555555", linewidth=0.8
            )
            ax.add_patch(rect)
            ax.text(
                ci + 0.5,
                ri + 0.58,
                txt,
                ha="center",
                va="center",
                fontsize=12.5 if txt == r"$\infty$" else 10.5,
                fontweight="bold",
                color=tcol,
            )
            ax.text(
                ci + 0.5,
                ri + 0.25,
                sub,
                ha="center",
                va="center",
                fontsize=7.3,
                color=tcol,
            )

    # Thick phase boundary separating bounded (k=2 or m<=1) from unbounded (k>=3 and m>=2)
    ax.plot([2, 2, 6], [5, 1, 1], color="#A61C1C", linewidth=2.8, solid_capstyle="round")

    # Clean subtitle / phase-transition banner above the plot (zero overlap with any cell!)
    ax.set_xlim(0, len(ms))
    ax.set_ylim(0, len(ks))
    ax.set_xticks([i + 0.5 for i in range(len(ms))])
    ax.set_xticklabels([f"$m = {m}$" for m in ms])
    ax.set_yticks([i + 0.5 for i in range(len(ks))])
    ax.set_yticklabels([f"$k = {k}$" for k in ks])
    ax.set_xlabel(r"Pauli periodicity $m(U) = \min\{t \geq 0 : U^{2^t} \in \mathcal{P}_n\}$")
    ax.set_ylabel(r"Target Clifford-hierarchy level $k$")
    ax.set_title(
        r"Complete Boundedness Phase Diagram of $L(n, k, m)$"
        "\n"
        r"$\mathrm{Sharp\ transition\ at\ }(k \geq 3,\; m \geq 2):\; L(n,k,m) \geq \lceil \log_2(n - c_m) \rceil + 3 \to \infty$",
        pad=10,
        fontsize=10.5,
        fontweight="bold",
    )

    # Legend patches
    leg_handles = [
        patches.Patch(facecolor=c_known_bnd, edgecolor="#555555", label=r"Bounded (known: $m=0$ or $k=2$)"),
        patches.Patch(facecolor=c_new_bnd, edgecolor="#555555", label=r"Bounded — Exact Collapse $L=k+1$ (Thm. 1)"),
        patches.Patch(facecolor=c_unbnd, edgecolor="#A61C1C", lw=1.3, label=r"Unbounded in $n$ (Thm. 2: $V_r$, $V_r \otimes W_m$)"),
    ]
    ax.legend(handles=leg_handles, loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, frameon=True)

    plt.tight_layout()
    fig.savefig(os.path.join(out_dir, "fig1_phase_diagram.png"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "fig1_phase_diagram.pdf"), bbox_inches="tight")
    plt.close(fig)


def make_fig2_scaling(out_dir: str) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.3))

    # Panel A: Achieved Pauli periodicity m(U) vs target qubits n
    ns_line = np.arange(1, 360)
    m_cliff = np.array([math.ceil(math.log2(2 * int(n))) for n in ns_line])

    Ms = list(range(4, 54))
    ns_c3 = [compute_nM(M)[0] for M in Ms]
    ms_c3 = [M + 1 for M in Ms]

    # Asymptotic linear reference line m = n / 9
    ax1.plot(ns_line, ns_line, linestyle=":", color="#888888", lw=1.2, label=r"Permutation ceiling $m \leq n$")
    ax1.plot(
        ns_line,
        m_cliff,
        color="#1F5A96",
        lw=2.1,
        label=r"Optimal Clifford ($k=2$): $\lceil \log_2(2n) \rceil$",
    )
    ax1.plot(
        ns_c3,
        ms_c3,
        color="#B8292F",
        lw=2.2,
        marker="o",
        markersize=3.2,
        markevery=3,
        label=r"Explicit $\mathcal{C}_3$ family $U_M$ (Thm. 4)",
    )
    ax1.plot(
        ns_line,
        ns_line / 9.0,
        linestyle="--",
        color="#D97706",
        lw=1.3,
        label=r"Proven lower bound $m > n/9$",
    )

    # Highlight first crossover at n = 16 (M = 5, m = 6 vs Clifford 5)
    ax1.scatter([16], [6], color="#0E7C5B", s=55, zorder=6, edgecolor="black", linewidth=0.7)
    ax1.annotate(
        r"First crossover: $n=16$" "\n" r"$m(U_5)=6 > 5$ (Clifford)",
        xy=(16, 6),
        xytext=(155, 14.5),
        fontsize=8.2,
        color="#0B5D44",
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.3", facecolor="#ECFAF4", edgecolor="#0E7C5B", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#0E7C5B", lw=1.2, connectionstyle="arc3,rad=-0.12"),
    )

    # Highlight M = 50 point (n = 341, m = 51 vs Clifford 10)
    ax1.scatter([341], [51], color="#B8292F", s=45, zorder=6, edgecolor="black", linewidth=0.7)
    ax1.annotate(
        r"$n=341:\; m=51$" "\n" r"vs. Clifford $m=10$",
        xy=(341, 51),
        xytext=(228, 25.5),
        fontsize=8.2,
        color="#8C1D18",
        bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFF5F5", edgecolor="#B8292F", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#B8292F", lw=1.2, connectionstyle="arc3,rad=0.12"),
    )

    ax1.set_xlim(0, 360)
    ax1.set_ylim(0, 62)
    ax1.set_xlabel(r"Number of target qubits $n$")
    ax1.set_ylabel(r"Exact Pauli periodicity $m(U)$")
    ax1.set_title(r"(a) Linear vs. Logarithmic Pauli Periodicity", fontweight="bold")
    ax1.grid(True, linestyle="--", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True)

    # Panel B: Qubit resource for catalyzed logical Z^{1/2^M} phase gate (log-scale Y)
    Ms_res = np.arange(4, 41)
    n_cliff_req = np.array([2 ** (int(M) - 2) + 1 for M in Ms_res], dtype=np.float64)
    n_c3_req = np.array([compute_nM(int(M))[0] for M in Ms_res], dtype=np.float64)

    ax2.semilogy(
        Ms_res,
        n_cliff_req,
        color="#1F5A96",
        lw=2.2,
        marker="s",
        markersize=3.4,
        markevery=3,
        label=r"Clifford target ($k=2$): $n \geq 2^{M-2} + 1$",
    )
    ax2.semilogy(
        Ms_res,
        n_c3_req,
        color="#B8292F",
        lw=2.2,
        marker="o",
        markersize=3.4,
        markevery=3,
        label=r"$\mathcal{C}_3$ target $U_M$: $n_M < 9M$ (exact)",
    )
    ax2.fill_between(Ms_res, n_c3_req, n_cliff_req, color="#E8F0FA", alpha=0.55)

    ax2.annotate(
        r"$M=40$ ($Z^{1/2^{40}}$):" "\n" r"Clifford: $2.75 \times 10^{11}$ qubits" "\n" r"$U_{40} \in \mathcal{C}_3$: $257$ qubits",
        xy=(40, 257),
        xytext=(20.5, 4e3),
        fontsize=8.3,
        color="#222222",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#FFFDF5", edgecolor="#555555", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#B8292F", lw=1.2),
    )

    ax2.set_xlim(4, 41)
    ax2.set_ylim(5, 2e12)
    ax2.set_xlabel(r"Target phase precision $M$ for logical $Z^{1/2^M}$")
    ax2.set_ylabel(r"Target qubits $n$ (log scale)")
    ax2.set_title(r"(b) Exponential Qubit Savings Inside $\mathcal{C}_\infty$", fontweight="bold")
    ax2.grid(True, which="both", linestyle="--", alpha=0.3)
    ax2.legend(loc="upper left", frameon=True)

    plt.tight_layout()
    fig.savefig(os.path.join(out_dir, "fig2_scaling_breakthrough.png"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "fig2_scaling_breakthrough.pdf"), bbox_inches="tight")
    plt.close(fig)


def make_fig3_constructions(out_dir: str) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.2))

    # --- Panel (a): Depth-3 Dihedral Gate V_r in C_3(r+1) ---
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 6.2)
    ax1.axis("off")
    ax1.set_title(r"(a) Depth-3 Dihedral Gate $V_r \in \mathcal{C}_3(r+1)$ ($m=2$)", fontweight="bold", pad=6)

    ys = [5.1, 4.1, 3.2, 2.3, 1.4, 0.5]
    labels = [r"$q_0$", r"$x_0$", r"$x_1$", r"$x_2$", r"$x_3$", r"$x_4$"]
    for y, lab in zip(ys, labels):
        ax1.plot([1.0, 9.2], [y, y], color="#333333", lw=1.1, zorder=1)
        ax1.text(0.75, y, lab, ha="right", va="center", fontsize=10)

    # Layer 1: ctrl_0(J_1) — Toffolis (q_0, x_0 -> x_1) and (q_0, x_2 -> x_3)
    r1 = patches.FancyBboxPatch((1.6, 1.0), 1.9, 4.5, boxstyle="round,pad=0.12", facecolor="#FCE8E6", edgecolor="#B8292F", lw=1.1, zorder=2)
    ax1.add_patch(r1)
    ax1.text(2.55, 5.75, r"Layer 1: $\mathrm{ctrl}_0(J_1)$", ha="center", va="bottom", fontsize=8.8, color="#8C1D18", fontweight="bold")
    for x_pos, c2, t in [(2.2, 4.1, 3.2), (2.95, 2.3, 1.4)]:
        ax1.plot([x_pos, x_pos], [5.1, t], color="#8C1D18", lw=1.3, zorder=3)
        ax1.scatter([x_pos, x_pos], [5.1, c2], color="#8C1D18", s=26, zorder=4)
        circ = patches.Circle((x_pos, t), 0.16, facecolor="white", edgecolor="#8C1D18", lw=1.3, zorder=4)
        ax1.add_patch(circ)
        ax1.plot([x_pos - 0.12, x_pos + 0.12], [t, t], color="#8C1D18", lw=1.1, zorder=5)
        ax1.plot([x_pos, x_pos], [t - 0.12, t + 0.12], color="#8C1D18", lw=1.1, zorder=5)

    # Layer 2: I_0 x J_2 — CNOT(1->2), CNOT(3->4)
    r2 = patches.FancyBboxPatch((4.2, 0.2), 1.6, 3.3, boxstyle="round,pad=0.12", facecolor="#E6F2FA", edgecolor="#1F5A96", lw=1.1, zorder=2)
    ax1.add_patch(r2)
    ax1.text(5.0, 5.75, r"Layer 2: $J_2$", ha="center", va="bottom", fontsize=8.8, color="#1B3B5F", fontweight="bold")
    for x_pos, c, t in [(4.7, 3.2, 2.3), (5.3, 1.4, 0.5)]:
        ax1.plot([x_pos, x_pos], [c, t], color="#1B3B5F", lw=1.3, zorder=3)
        ax1.scatter([x_pos], [c], color="#1B3B5F", s=26, zorder=4)
        circ = patches.Circle((x_pos, t), 0.16, facecolor="white", edgecolor="#1B3B5F", lw=1.3, zorder=4)
        ax1.add_patch(circ)
        ax1.plot([x_pos - 0.12, x_pos + 0.12], [t, t], color="#1B3B5F", lw=1.1, zorder=5)
        ax1.plot([x_pos, x_pos], [t - 0.12, t + 0.12], color="#1B3B5F", lw=1.1, zorder=5)

    # Layer 3: X_0 x J_1 — X on q_0, CNOT(0->1), CNOT(2->3)
    r3 = patches.FancyBboxPatch((6.5, 1.0), 1.9, 4.5, boxstyle="round,pad=0.12", facecolor="#E6F2FA", edgecolor="#1F5A96", lw=1.1, zorder=2)
    ax1.add_patch(r3)
    ax1.text(7.45, 5.75, r"Layer 3: $X_0 \otimes J_1$", ha="center", va="bottom", fontsize=8.8, color="#1B3B5F", fontweight="bold")
    xbox = patches.FancyBboxPatch((7.15, 4.86), 0.6, 0.48, boxstyle="round,pad=0.05", facecolor="white", edgecolor="#1B3B5F", lw=1.3, zorder=4)
    ax1.add_patch(xbox)
    ax1.text(7.45, 5.1, r"$X$", ha="center", va="center", fontsize=9.5, fontweight="bold", color="#1B3B5F", zorder=5)
    for x_pos, c, t in [(7.1, 4.1, 3.2), (7.8, 2.3, 1.4)]:
        ax1.plot([x_pos, x_pos], [c, t], color="#1B3B5F", lw=1.3, zorder=3)
        ax1.scatter([x_pos], [c], color="#1B3B5F", s=26, zorder=4)
        circ = patches.Circle((x_pos, t), 0.16, facecolor="white", edgecolor="#1B3B5F", lw=1.3, zorder=4)
        ax1.add_patch(circ)
        ax1.plot([x_pos - 0.12, x_pos + 0.12], [t, t], color="#1B3B5F", lw=1.1, zorder=5)
        ax1.plot([x_pos, x_pos], [t - 0.12, t + 0.12], color="#1B3B5F", lw=1.1, zorder=5)

    ax1.text(
        5.1,
        -0.12,
        r"$V_r^2 = (I_0 \otimes J_1)\,\mathrm{ctrl}_0(B^{-2}),\;\; V_r^4 = I,\;\; \ell_{r+2}(C(V_r)) \geq \lceil \log_2 r \rceil + 3$",
        ha="center",
        va="top",
        fontsize=8.6,
        color="#222222",
    )

    # --- Panel (b): Bipartite Strictly Lower-Unitriangular Mahler Counter U_M in C_3(n_M) ---
    ax2.set_xlim(-0.2, 10.4)
    ax2.set_ylim(0, 6.2)
    ax2.axis("off")
    ax2.set_title(r"(b) Bipartite Mahler Counter $U_M = \phi_M \circ \mu_M \in \mathcal{C}_3(n_M)$", fontweight="bold", pad=6)

    # Read register box (top) and Write register box (bottom)
    box_R = patches.FancyBboxPatch((0.2, 3.65), 4.1, 1.9, boxstyle="round,pad=0.14", facecolor="#E6F2FA", edgecolor="#1F5A96", lw=1.2)
    box_W = patches.FancyBboxPatch((0.2, 0.85), 4.1, 1.9, boxstyle="round,pad=0.14", facecolor="#FCE8E6", edgecolor="#B8292F", lw=1.2)
    ax2.add_patch(box_R)
    ax2.add_patch(box_W)
    ax2.text(2.25, 5.2, r"Read Register $R$", ha="center", va="center", fontsize=9.4, fontweight="bold", color="#1B3B5F")
    ax2.text(2.25, 4.42, r"Stage 0: $r_0, d_0$ (deg $1, 2$)" "\n" r"Stage $k$: $r_k[, d_k]$ (deg $D_w{+}1[, {+}2]$)", ha="center", va="center", fontsize=7.6, color="#1B3B5F")
    ax2.text(2.25, 2.4, r"Write Register $W$", ha="center", va="center", fontsize=9.4, fontweight="bold", color="#8C1D18")
    ax2.text(2.25, 1.6, r"Stage $k$: $w_k$ (deg $a_k + b_k + 1$)" "\n" r"Disjoint bits: $a_k \wedge b_k = 0$", ha="center", va="center", fontsize=7.7, color="#8C1D18")

    # Arrows between R and W for mu and phi
    ax2.annotate(
        "",
        xy=(1.85, 2.85),
        xytext=(1.85, 3.55),
        arrowprops=dict(arrowstyle="->", color="#B8292F", lw=2.0),
    )
    ax2.text(1.72, 3.2, r"$\mu_M$ (Toffolis)", ha="right", va="center", fontsize=7.8, color="#8C1D18", fontweight="bold")

    ax2.annotate(
        "",
        xy=(2.75, 3.55),
        xytext=(2.75, 2.85),
        arrowprops=dict(arrowstyle="->", color="#1F5A96", lw=2.0),
    )
    ax2.text(2.88, 3.2, r"$\phi_M$ (CNOTs)", ha="left", va="center", fontsize=7.8, color="#1B3B5F", fontweight="bold")

    # Right half: Phase 1 -> Phase 2 degree progression diagram
    box_p1 = patches.FancyBboxPatch((4.95, 3.65), 5.1, 1.9, boxstyle="round,pad=0.14", facecolor="#F4F6F9", edgecolor="#4A5568", lw=1.1)
    box_p2 = patches.FancyBboxPatch((4.95, 0.85), 5.1, 1.9, boxstyle="round,pad=0.14", facecolor="#ECFAF4", edgecolor="#0E7C5B", lw=1.2)
    ax2.add_patch(box_p1)
    ax2.add_patch(box_p2)

    ax2.text(7.5, 5.2, r"Phase 1 ($Q = 2^{r-2}$ stages, $2$ q/stage)", ha="center", va="center", fontsize=8.3, fontweight="bold", color="#2D3748")
    ax2.text(
        7.5,
        4.38,
        r"$(4t{-}3,\; 2) \mapsto 4t{+}1$   (all $t \leq Q$)"
        "\n"
        r"Yields $P_r = 2^r{+}1$, $Y_r = 2^r{-}c_r$, all $c_m{-}1$",
        ha="center",
        va="center",
        fontsize=7.6,
        color="#2D3748",
    )

    ax2.annotate("", xy=(7.5, 2.85), xytext=(7.5, 3.55), arrowprops=dict(arrowstyle="->", color="#0E7C5B", lw=1.9))

    ax2.text(7.5, 2.42, r"Phase 2 ($2(M{-}r)$ stages, $5$ q/bit)", ha="center", va="center", fontsize=8.3, fontweight="bold", color="#0E5A43")
    ax2.text(
        7.5,
        1.55,
        r"2a: $(2^m{+}1,\; 2^m{-}c_m) \mapsto 2^{m+1}{-}c_{m+1}$"
        "\n"
        r"2b: $(2^{m+1}{-}c_{m+1},\; c_{m+1}{-}1) \mapsto 2^{m+1}{+}1$",
        ha="center",
        va="center",
        fontsize=7.6,
        color="#0E5A43",
    )

    ax2.text(
        5.1,
        -0.12,
        r"Final degree $2^M + 1 \Rightarrow m(U_M) = M + 1$ with $n_M < 9M$ qubits, $U_M \in \mathcal{T}_{n_M} \cap \mathcal{C}_3(n_M)$",
        ha="center",
        va="top",
        fontsize=8.3,
        color="#222222",
    )

    plt.tight_layout()
    fig.savefig(os.path.join(out_dir, "fig3_constructions.png"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "fig3_constructions.pdf"), bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out_dir = os.path.join(root, "figures")
    os.makedirs(out_dir, exist_ok=True)
    make_fig1_phase_diagram(out_dir)
    make_fig2_scaling(out_dir)
    make_fig3_constructions(out_dir)
    print(f"Generated 3 figures (PNG + PDF) in {out_dir}")


if __name__ == "__main__":
    main()
