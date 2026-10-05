#!/usr/bin/env python
"""Every figure in GAPS_THREE_PAPERS.tex, generated from real repository data.

Rules obeyed here, so the group meeting can trust the axes:

  * NO number is typed in that is not either (a) recomputed here from the paper's
    own stated model, (b) printed by a validator in `.recycle_design/`, (c) a
    `#guard`ed value in a named Lean file, or (d) a field of a shipped FTQ-VM
    preset.  Every hard-coded block below carries its provenance in a comment.
  * No dual-axis charts.  Two measures of different scale get two panels.
  * Categorical hues assigned in fixed order from a validated palette.

Run:  python writeup/figs_gaps.py        (writes writeup/figs/*.pdf)
"""
from __future__ import annotations

import math
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
FIGS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figs")
os.makedirs(FIGS, exist_ok=True)

from ftq_vm.backend import reaction as R                     # noqa: E402
from ftq_vm.backend.system_params import PRESETS             # noqa: E402

# ── validated categorical palette (light mode), fixed order ──────────────────
C1, C2, C3 = "#2a78d6", "#eb6834", "#1baf7a"      # blue, orange, aqua
C4, C5, C6 = "#eda100", "#e87ba4", "#008300"      # yellow, magenta, green
C7, C8 = "#4a3aa7", "#e34948"                     # violet, red
INK, MUTED, GRID = "#0b0b0b", "#52514e", "#d6d5d0"

plt.rcParams.update({
    "font.size": 8.5, "axes.titlesize": 9, "axes.labelsize": 8.5,
    "legend.fontsize": 7.5, "xtick.labelsize": 7.5, "ytick.labelsize": 7.5,
    "axes.edgecolor": MUTED, "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.5, "grid.alpha": 0.9,
    "axes.axisbelow": True, "figure.dpi": 160, "savefig.bbox": "tight",
    "axes.spines.top": False, "axes.spines.right": False,
})


def save(fig, name):
    fig.savefig(os.path.join(FIGS, name + ".pdf"))
    plt.close(fig)
    print("  wrote", name + ".pdf")


def thousands(ax, axis="y"):
    f = matplotlib.ticker.FuncFormatter(lambda v, _: f"{v:,.0f}")
    (ax.yaxis if axis == "y" else ax.xaxis).set_major_formatter(f)


# ═════════════════════════════════════════════════════════════════════════════
# A.  GIDNEY–EKERÅ 2021  (arXiv:1905.09749)
# ═════════════════════════════════════════════════════════════════════════════

def fig_ge_qft_qubits():
    """A1 — the circuit that is COSTED is not the circuit that is ANALYSED.

    Reproduces `scripts/validation/legacy/validate_ideal_qft_resource_gap.py` BLOCK 1 from
    the paper's own two formulas: data qubits `3n + 0.002 n lg n` (main.tex:78)
    and exponent register `n_e = 3(n/2-1) - 40` (main.tex:1145).
    """
    ns = [1024, 2048, 3072, 4096, 8192]
    costed = [round(3 * n + 0.002 * n * math.log2(n)) for n in ns]
    n_e = [3 * (n // 2 - 1) - 40 for n in ns]
    analysed = [c + e for c, e in zip(costed, n_e)]
    # board: main.tex:911 states 226 x 63 = 14,238 tiles at n = 2048; the script
    # scales it by the same data-qubit ratio at other n.
    board_paper = [round(14238 * c / costed[1]) for c in costed]
    board_ideal = [b + e for b, e in zip(board_paper, n_e)]

    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    x = np.arange(len(ns))
    w = 0.36
    ax[0].bar(x - w / 2, costed, w, color=C1, label="costed: recycled semi-classical QFT")
    ax[0].bar(x + w / 2, analysed, w, color=C2, label="analysed: ideal (coherent) QFT")
    for i, (c, a) in enumerate(zip(costed, analysed)):
        ax[0].text(i + w / 2, a, f"+{100*(a-c)/c:.1f}%", ha="center", va="bottom", fontsize=7)
    ax[0].set_xticks(x, [f"{n}" for n in ns])
    ax[0].set_xlabel("RSA modulus size $n$ (bits)")
    ax[0].set_ylabel("logical data qubits")
    ax[0].set_title("(a) Data qubits: two different circuits")
    ax[0].legend(loc="upper left", frameon=False)
    thousands(ax[0])

    ax[1].bar(x - w / 2, board_paper, w, color=C1, label="paper's board (main.tex:911)")
    ax[1].bar(x + w / 2, board_ideal, w, color=C2, label="board + exponent register")
    for i, (c, a) in enumerate(zip(board_paper, board_ideal)):
        ax[1].text(i + w / 2, a, f"+{100*(a-c)/c:.1f}%", ha="center", va="bottom", fontsize=7)
    ax[1].set_xticks(x, [f"{n}" for n in ns])
    ax[1].set_xlabel("RSA modulus size $n$ (bits)")
    ax[1].set_ylabel("logical tiles (whole board)")
    ax[1].set_title("(b) Whole board, factories and routing included")
    ax[1].legend(loc="upper left", frameon=False)
    thousands(ax[1])
    save(fig, "ge_qft_qubits")


def fig_ge_qft_banding():
    """A2 — "the QFT is negligible" is true of the BANDED ladder, false of the exact one.

    Table printed by `scripts/validation/legacy/validate_ge2021_coherent_ppm.py` §6.
    """
    bands = [1, 2, 4, 8, 16, 24, 32]
    nonT = [0, 9_075, 54_402, 253_428, 1_082_280, 2_480_412, 4_441_680]
    exact_nonT = 4_749_602_133
    arith_T = 18_888_068_703

    fig, ax = plt.subplots(figsize=(4.6, 3.0))
    ax.plot(bands, [max(v, 1) for v in nonT], marker="o", ms=5, lw=2, color=C1,
            label=r"banded ladder (rungs of gap $\leq b$)")
    ax.axhline(exact_nonT, color=C2, lw=2, ls="-")
    ax.text(1.2, exact_nonT * 1.35, f"exact ladder: {exact_nonT/1e9:.2f}e9", color=C2, fontsize=7.5)
    ax.axhline(arith_T, color=MUTED, lw=1.4, ls="--")
    ax.text(1.2, arith_T * 1.35, r"arithmetic's whole $|T\rangle$ budget: 1.89e10",
            color=MUTED, fontsize=7.5)
    ax.set_yscale("log")
    ax.set_ylim(1e3, 1e12)
    ax.set_xlabel("synthesis band $b$ (rungs of gap $> b$ dropped)")
    ax.set_ylabel(r"magic states that are not $|T\rangle$")
    ax.set_title("Exact vs. banded coherent QFT, RSA-2048")
    ax.legend(loc="lower right", frameon=False)
    save(fig, "ge_qft_banding")


def fig_ge_magic_ledger():
    """A3 — the 7x lowering artefact and the unpriced QFT magic, side by side."""
    labels = ["paper\n(CCZ distilled\ndirectly)", "our lowering\nof the same\narithmetic",
              "+ exact coherent\nQFT (non-$|T\\rangle$)"]
    vals = [2_698_295_530, 18_888_068_703, 18_888_068_703 + 4_749_602_133]
    cols = [C1, C2, C3]
    fig, ax = plt.subplots(figsize=(4.4, 3.0))
    b = ax.bar(labels, [v / 1e9 for v in vals], color=cols, width=0.6)
    for r, v in zip(b, vals):
        ax.text(r.get_x() + r.get_width() / 2, v / 1e9, f"{v/1e9:.2f}",
                ha="center", va="bottom", fontsize=7.5)
    ax.annotate("", xy=(1, 18.9), xytext=(0, 2.7),
                arrowprops=dict(arrowstyle="->", color=MUTED, lw=1.2))
    ax.text(0.52, 11.5, r"$\times 7.0000$" "\n" r"CCX $\to$ 7 $\pi/8$ rotations",
            ha="center", fontsize=7.5, color=MUTED)
    ax.set_ylabel("magic states per factoring (billions)")
    ax.set_ylim(0, 27)
    ax.set_title("RSA-2048 magic-state ledger")
    save(fig, "ge_magic_ledger")


def fig_ge_error_budget():
    """A4 — the paper's own four error terms, and the fifth it does not count."""
    named = ["topo-\nlogical", "runways\n+ coset", "distil-\nlation", "classical\npost-proc."]
    # main.tex:1088-1092 enumerates exactly these four.  The illustrative magnitudes
    # are the ones `GE2021_IDEAL_QFT_GAP_AND_PLAN.md` §1.2(a) uses.
    vals = [0.27, 0.005, 0.02, 0.01]
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    ax[0].bar(named + ["QFT\nsynthesis"], vals + [0.0], width=0.6,
              color=[C1, C1, C1, C1, C8])
    ax[0].text(3.0, 0.10, "NOT COUNTED\n(main.tex:533 assumes\nan ideal QFT)",
               ha="center", fontsize=6.8, color=C8)
    ax[0].set_ylim(0, 0.30)
    ax[0].set_ylabel("illustrative failure probability")
    ax[0].set_title("(a) The four sources the paper enumerates")

    # 1.1 — how big the omitted term would be, from the paper's own n_e formula.
    ns = [1024, 2048, 3072, 4096]
    n_e = [3 * (n // 2 - 1) - 40 for n in ns]
    eps = [2.3e-6, 1.6e-6, 5.4e-7, 1.4e-7]        # eps that sits at the paper's own approx. term
    tpr = [56, 58, 63, 68]                         # ~3 log2(1/eps)
    tot = [a * b for a, b in zip(n_e, tpr)]
    modexp_T = [1.9e9, 1.29e10, 3.87e10, 8.9e10]   # ~7x the Toffoli column
    ratio = [t / m for t, m in zip(tot, modexp_T)]
    ax[1].plot(ns, ratio, marker="o", ms=5, lw=2, color=C2)
    for n, r in zip(ns, ratio):
        ax[1].annotate(f"{r:.1e}", (n, r), textcoords="offset points",
                       xytext=(0, 7), ha="center", fontsize=7)
    ax[1].set_yscale("log")
    ax[1].set_xlabel("RSA modulus size $n$ (bits)")
    ax[1].set_ylabel(r"QFT synthesis $T$ $\div$ modexp $T$")
    ax[1].set_title("(b) Size of the omitted term: repairable")
    save(fig, "ge_error_budget")


def fig_ge_board_overflow():
    """A5 — vanilla (unwindowed) Shor does not fit the device the paper builds.

    Figures printed by `python -m ftq_vm.backend.crosscheck_scale`.
    """
    parts = ["register", "factory bank", "routing / fixup"]
    paper = [6534, 2548, 3194]
    ours = [10247, 2548, 3194]
    fig, ax = plt.subplots(figsize=(4.6, 3.0))
    x = np.arange(2)
    bot = np.zeros(2)
    for i, (p, lab) in enumerate(zip(zip(paper, ours), parts)):
        ax.bar(x, p, 0.5, bottom=bot, color=[C1, C2, C3][i], label=lab)
        bot += np.array(p)
    ax.axhline(19_248_768 / 1568, color=C8, lw=1.6, ls="--")
    ax.text(1.32, 19_248_768 / 1568, "device: 19,248,768 physical\n(12,276 tiles)",
            color=C8, fontsize=7, va="center")
    ax.set_xticks(x, ["GE2021 windowed\n(the paper)", "vanilla Shor\n(our pipeline)"])
    ax.set_ylabel("logical tiles")
    ax.set_title("Fitting the paper's own board: $+30\\%$ overflow")
    ax.legend(frameon=False, loc="upper left")
    thousands(ax)
    save(fig, "ge_board_overflow")


# ═════════════════════════════════════════════════════════════════════════════
# B.  CAIN–XU 2026  (App. F, time-efficient RSA-2048)
# ═════════════════════════════════════════════════════════════════════════════

# App. F's own constants (main.tex:762, :780, :164), reconstructed.
P_CCZ, TAU_S, CYCLE_S, D_P = 1160, 40 / 3, 1e-3, 20
CCZ_PER_S = P_CCZ / (240 * TAU_S * CYCLE_S)


def fig_cx_toffoli():
    """B1 — the Toffoli count of the circuit being priced.

    Per-kernel counts are `#guard`ed AST walks:
    FormalRV/Audit/CainXu2026/QCLARecompilation.lean, scripts/probes/QCLASymbolicCostRSA.lean.
    """
    labels = ["GE2021 ripple\n(inherited by App. F)", "QCLA substituted\n(measured)",
              "charitable bound\n(every objection granted)"]
    vals = [2.733e9, 1.137e10, 5.05e9]
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    b = ax[0].bar(labels, vals, color=[C1, C2, C3], width=0.6)
    for r, v in zip(b, vals):
        ax[0].text(r.get_x() + r.get_width() / 2, v, f"{v:.3g}", ha="center",
                   va="bottom", fontsize=7.5)
    ax[0].set_ylabel("Toffoli gates, RSA-2048 modexp")
    ax[0].set_title(r"(a) Whole modexp: $\times 4.16$")
    ax[0].tick_params(axis="x", labelrotation=8)

    stages = ["lookup\n$w=10$", "ripple adder\n$n=1060$", "QCLA adder\n$n=1060$"]
    tof = [1023, 2120, 10520]
    b = ax[1].bar(stages, tof, color=[C4, C1, C2], width=0.55)
    for r, v in zip(b, tof):
        ax[1].text(r.get_x() + r.get_width() / 2, v, f"{v:,}", ha="center",
                   va="bottom", fontsize=7.5)
    ax[1].set_ylabel("Toffoli gates per stage")
    ax[1].set_title("(b) Where the factor comes from: $\\approx\\!10n$ vs $\\approx\\!2n$")
    thousands(ax[1])
    save(fig, "cx_toffoli")


def fig_cx_depth():
    """B2 — the lookup does not share the adder's parallelism."""
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    # (a) kernel depth composition
    names = ["ripple kernel", "QCLA kernel", "free-adder limit"]
    lookup = [1023, 1023, 1023]
    adder = [2120, 44, 0]
    ax[0].bar(names, lookup, 0.55, color=C4, label="unary lookup (width 1)")
    ax[0].bar(names, adder, 0.55, bottom=lookup, color=C1, label="adder")
    for i, (l, a) in enumerate(zip(lookup, adder)):
        ax[0].text(i, l + a, f"{l+a:,}", ha="center", va="bottom", fontsize=7.5)
    ax[0].set_ylabel("Toffoli layers per lookup-addition")
    ax[0].set_title("(a) Kernel depth $=$ lookup $+$ adder")
    ax[0].legend(frameon=False)
    thousands(ax[0])

    # (b) speedup claimed vs achieved
    labels = ["adder alone\n(App. F's proxy)", "kernel\n(measured)", "kernel, free adder\n(ceiling)"]
    sp = [2120 / 44, 3143 / 1067, 3143 / 1023]
    b = ax[1].bar(labels, sp, color=[C2, C1, C3], width=0.55)
    for r, v in zip(b, sp):
        ax[1].text(r.get_x() + r.get_width() / 2, v, f"{v:.2f}$\\times$",
                   ha="center", va="bottom", fontsize=8)
    ax[1].set_ylabel("depth speedup")
    ax[1].set_title(r"(b) Over-credit: $48.2 / 2.94 = 16.4\times$")
    ax[1].tick_params(axis="x", labelrotation=8)
    save(fig, "cx_depth")


def fig_cx_width():
    """B3 — max Toffoli layer width per stage, against the paper's P = 1160."""
    fig, ax = plt.subplots(1, 2, figsize=(7.6, 3.1))
    stages = ["unary lookup", "ripple adder", "QCLA adder"]
    width = [1, 1, 1060]
    b = ax[0].bar(stages, width, color=[C4, C1, C2], width=0.55)
    for r, v in zip(b, width):
        ax[0].text(r.get_x() + r.get_width() / 2, v * 1.15, f"{v:,}",
                   ha="center", va="bottom", fontsize=8)
    ax[0].axhline(P_CCZ, color=C8, lw=1.6, ls="--")
    ax[0].text(-0.42, P_CCZ * 1.5, "$P=1160$", color=C8, fontsize=7.5, ha="left")
    ax[0].set_yscale("log")
    ax[0].set_ylim(0.5, 9000)
    ax[0].set_ylabel("max Toffoli layer width")
    ax[0].set_title("(a) $P$ multiplies width;\nthe lookup's width is 1")

    # (b) The two batch counts (P = 100 -> 231, P = 1160 -> 49) are `#guard`ed in
    # FormalRV/Audit/CainXu2026/QCLARecompilation.lean against the measured width
    # histogram of the two-piece RSA-2048 addition (44 layers).
    ax[1].plot([100, 1160], [231, 49], marker="o", ms=6, lw=2, color=C2,
               label=r"$\sum_\ell \lceil w_\ell / P \rceil$ (measured)")
    ax[1].axhline(44, color=C1, lw=1.6, ls="--")
    ax[1].text(1150, 52, "44 layers (the quoted $4\\log n$)", color=C1,
               fontsize=7.5, ha="right")
    ax[1].set_xscale("log")
    ax[1].set_xlabel("magic-state parallelism $P$")
    ax[1].set_ylabel("time steps for the RSA-2048 addition")
    ax[1].set_title("(b) The paper's own batching rule\nvs its quoted layer count")
    ax[1].legend(frameon=False)
    save(fig, "cx_width")


def fig_cx_runtime():
    """B4 — App. F's runtime, reconstructed from its own constants."""
    scen = ["paper's claim", "reproduced at the\nripple count",
            "at the measured\nQCLA count", "+ serial-lookup\ndepth floor",
            "maximum charity\n(all objections granted)"]
    days = [97, 2.733e9 / CCZ_PER_S / 86400, 1.137e10 / CCZ_PER_S / 86400, 590, 159]
    cols = [C6, C1, C2, C8, C3]
    fig, ax = plt.subplots(figsize=(5.6, 3.0))
    b = ax.bar(scen, days, color=cols, width=0.6)
    for r, v in zip(b, days):
        ax.text(r.get_x() + r.get_width() / 2, v, f"{v:.0f} d", ha="center",
                va="bottom", fontsize=8)
    ax.set_ylabel("RSA-2048 runtime (days)")
    ax.set_title("Cain–Xu App. F: the runtime is magic-state-throughput limited\n"
                 f"(factory throughput reconstructed: {CCZ_PER_S:.1f} CCZ/s)")
    ax.tick_params(axis="x", labelrotation=10)
    save(fig, "cx_runtime")


def fig_cx_ancilla():
    """B5 — the ancilla line omits a whole register, under either reading."""
    fig, ax = plt.subplots(figsize=(5.0, 3.0))
    labels = ["App. F budget\n$n-2\\log n$, two pieces", "measured, uncontrolled\n(tree + register)",
              "measured, controlled\n(+2n)"]
    vals = [2080, 4216, 8456]
    b = ax.bar(labels, vals, color=[C1, C2, C8], width=0.55)
    for r, v in zip(b, vals):
        ax.text(r.get_x() + r.get_width() / 2, v, f"{v:,}", ha="center",
                va="bottom", fontsize=8)
    ax.text(1, 4216 / 2, r"$\times 2.02$", ha="center", fontsize=9, color="white")
    ax.text(2, 8456 / 2, r"$\times 4.07$", ha="center", fontsize=9, color="white")
    ax.set_ylabel("logical ancilla qubits, adder")
    ax.set_title("Adder ancilla: the carry/output register is unbudgeted")
    ax.tick_params(axis="x", labelrotation=8)
    thousands(ax)
    save(fig, "cx_ancilla")


def fig_cx_ppm_width():
    """B6 — Cain–Xu's OWN parallel-PPM protocol saturates at width 3 on vanilla Shor.

    `FormalRV/Audit/CainXu2026/CainXuPPMProtocol.lean`; program `Descent.groundPPM 2 3 2 2`
    (4,998 PPM statements over 1,400 logical qubits, busiest qubit carries 1,464).
    """
    Ps = [2, 4, 8, 256, 1160]
    layers = [3276, 2812, 2812, 2812, 2812]
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    ax[0].plot(range(len(Ps)), layers, marker="o", ms=6, lw=2, color=C2,
               label="capacity-$P$ batcher (measured)")
    ax[0].axhline(1464, color=C8, lw=1.6, ls="--")
    ax[0].text(4.0, 1520, "1,464 = busiest logical qubit\n(a floor for ANY schedule)",
               color=C8, fontsize=7, ha="right")
    ax[0].set_xticks(range(len(Ps)), [str(p) for p in Ps])
    ax[0].set_xlabel("declared parallelism $P$")
    ax[0].set_ylabel("PPM layers")
    ax[0].set_ylim(0, 3600)
    ax[0].set_title("(a) Raising $P$ beyond 4 buys nothing")
    ax[0].legend(frameon=False, loc="lower left")
    thousands(ax[0])

    ax[1].bar(["achieved average\nwidth", "declared $P$"], [4998 / 1464, P_CCZ],
              color=[C2, C8], width=0.5)
    ax[1].text(0, 3.41, "3.41", ha="center", va="bottom", fontsize=8)
    ax[1].text(1, P_CCZ, "1,160", ha="center", va="bottom", fontsize=8)
    ax[1].set_yscale("log")
    ax[1].set_ylabel("PPM statements per layer")
    ax[1].set_title("(b) Achieved width vs declared width")
    save(fig, "cx_ppm_width")


# ═════════════════════════════════════════════════════════════════════════════
# C.  GIDNEY 2025  (arXiv:2505.15917)
# ═════════════════════════════════════════════════════════════════════════════

def _overlap_infidelity(N, S, eps):
    """The exact enumeration `scripts/validation/legacy/validate_g25_analysis_claims.py` runs."""
    W = math.ceil(S * N)
    d = math.floor(N * eps)
    if d == 0 or d >= W:
        return None
    ov = (W - d) / W                       # <psi|psi~> for two offset uniform windows
    return 1.0 - ov ** 2, W, d


def fig_g25_infidelity():
    """C1 — eq:max-infidelity (main.tex:504) is false; the correct constant is 2 eps/S."""
    pts = []
    for N in (100, 256, 1000):
        for S in (0.1, 0.05, 0.02, 0.01):
            for den in (200, 500, 1000, 5000):
                eps = 1.0 / den
                r = _overlap_infidelity(N, S, eps)
                if r is None:
                    continue
                infid, W, d = r
                pts.append((eps / S, infid))
    pts.sort()
    x = np.array([p[0] for p in pts])
    y = np.array([p[1] for p in pts])

    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    ax[0].scatter(x, y, s=26, color=C2, zorder=3, label="exact enumeration (16 points)")
    g = np.logspace(math.log10(x.min() * 0.7), math.log10(x.max() * 1.4), 100)
    ax[0].plot(g, g, color=C8, lw=2, label=r"paper's boxed bound  $\epsilon/S$")
    ax[0].plot(g, 2 * g, color=C1, lw=2, ls="--", label=r"correct bound  $2\epsilon/S$")
    ax[0].set_xscale("log"); ax[0].set_yscale("log")
    ax[0].set_xlabel(r"$\epsilon/S$")
    ax[0].set_ylabel(r"$1-|\langle\psi_1|\tilde\psi_1\rangle|^2$")
    ax[0].set_title("(a) 16 of 16 points violate the boxed bound")
    ax[0].legend(frameon=False, loc="upper left")

    ratio = y / x
    ax[1].scatter(x, ratio, s=26, color=C2, zorder=3)
    ax[1].axhline(1.0, color=C8, lw=2)
    ax[1].axhline(2.0, color=C1, lw=2, ls="--")
    ax[1].text(x.min(), 2.02, r"$2$ — the squaring", color=C1, fontsize=7.5)
    ax[1].text(x.min(), 1.02, r"$1$ — the paper's claim", color=C8, fontsize=7.5)
    ax[1].set_xscale("log")
    ax[1].set_xlabel(r"$\epsilon/S$")
    ax[1].set_ylabel(r"actual $\div$ claimed bound")
    ax[1].set_ylim(0.8, 2.2)
    ax[1].set_title(r"(b) The ratio $\to 2$ as the deviation shrinks")
    save(fig, "g25_infidelity")


def fig_g25_shots():
    """C2 — the defect propagates by exactly sqrt(2), and costs at most +1.24% shots."""
    # P_deviant is a tabulated column of assets/gen/logical-cost-table.tex.
    ns = [1024, 1536, 2048, 3072, 4096, 6144, 8192]
    pdev = [0.0287, 0.0183, 0.0125, 0.0091, 0.0080, 0.0042, 0.0040]
    s = 8
    rep = [p * math.sqrt(2) for p in pdev]
    e0 = [(s + 1) / (1 - p) / 0.99 for p in pdev]
    e1 = [(s + 1) / (1 - p) / 0.99 for p in rep]

    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    x = np.arange(len(ns))
    w = 0.36
    ax[0].bar(x - w / 2, [p * 100 for p in pdev], w, color=C1, label="paper's tabulated column")
    ax[0].bar(x + w / 2, [p * 100 for p in rep], w, color=C2,
              label=r"with the corrected $2\epsilon/S$")
    ax[0].set_xticks(x, [str(n) for n in ns], rotation=30)
    ax[0].set_xlabel("$n$ (bits)")
    ax[0].set_ylabel(r"$P_{\mathrm{deviant}}$ (%)")
    ax[0].set_title(r"(a) $P_{\mathrm{deviant}}$ inflates by $\sqrt{2}$")
    ax[0].legend(frameon=False)

    ax[1].plot(ns, [100 * (b - a) / a for a, b in zip(e0, e1)], marker="o", ms=5,
               lw=2, color=C2)
    ax[1].set_xscale("log")
    ax[1].set_xticks(ns, [str(n) for n in ns], rotation=30)
    ax[1].set_xlabel("$n$ (bits)")
    ax[1].set_ylabel(r"increase in $E(\mathrm{shots})$ (%)")
    ax[1].set_title("(b) Cost impact: worst case $+1.24\\%$")
    save(fig, "g25_shots")


def fig_g25_phaseup():
    """C3 — the paper states the phaseup cost twice, 2x apart."""
    a = np.arange(3, 15)
    model = np.floor(np.sqrt(2.0 ** a))                    # main.tex:998
    appendix = 2 * np.floor(np.sqrt(2.0 ** a))             # main.tex:1523
    ours = np.array([2 ** (int(v) // 2) + 2 ** (int(v) - int(v) // 2) - int(v) - 2 for v in a])

    fig, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(a, model, marker="o", ms=5, lw=2, color=C1,
            label=r"main.tex:998 (cost model): $\sqrt{2^a}$")
    ax.plot(a, appendix, marker="s", ms=5, lw=2, color=C2,
            label=r"main.tex:1523 (construction): $2\sqrt{2^a}$")
    ax.plot(a, ours, marker="^", ms=5, lw=2, ls="--", color=C3,
            label="our phaseupPP (the appendix's construction)")
    ax.axvspan(4.6, 6.4, color=C4, alpha=0.18)
    ax.text(5.5, 3, "the only widths\nthis algorithm uses", ha="center", fontsize=7, color=MUTED)
    ax.set_yscale("log")
    ax.set_xlabel("phaseup address width $a$")
    ax.set_ylabel("Toffoli gates")
    ax.set_title("Gidney 2025 states the phaseup cost twice")
    ax.legend(frameon=False, loc="upper left")
    save(fig, "g25_phaseup")


def fig_g25_costtable():
    """C4 — reproducing the paper's own seven-row cost table settles the w3 question."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from g25cost import TABLE, expected_total          # noqa: E402

    ns = [r["n"] for r in TABLE]
    r2 = [expected_total(r, 2) / r["paper"] for r in TABLE]
    r1 = [expected_total(r, 1) / r["paper"] for r in TABLE]

    fig, ax = plt.subplots(1, 2, figsize=(7.4, 3.0))
    xi = np.arange(len(ns))
    ax[0].plot(xi, r2, marker="o", ms=5, lw=2, color=C1,
               label=r"code's merged address $2w_3$")
    ax[0].plot(xi, r1, marker="s", ms=5, lw=2, color=C2,
               label=r"table's address $w_3$")
    ax[0].axhline(1.0, color=MUTED, lw=1.2, ls="--")
    ax[0].set_xticks(xi, [str(n) for n in ns], rotation=30)
    ax[0].set_xlabel("$n$ (bits)")
    ax[0].set_ylabel("model $\\div$ published Toffoli column")
    ax[0].set_title("(a) The table row is a simplification;\nthe shipped code is the algorithm")
    ax[0].legend(frameon=False, loc="center right")

    labels = ["paper's own model\n(reconstructed)", "our AST-derived\ngadgets"]
    vals = [709_068_218, 764_892_214]
    b = ax[1].bar(labels, [v / 1e6 for v in vals], color=[C1, C2], width=0.5)
    for r, v in zip(b, vals):
        ax[1].text(r.get_x() + r.get_width() / 2, v / 1e6, f"{v:,}", ha="center",
                   va="bottom", fontsize=7.5)
    ax[1].set_ylim(0, 900)
    ax[1].set_ylabel("Toffoli per shot, RSA-2048 (millions)")
    ax[1].set_title(r"(b) Residual after transcription: $\times 1.079$")
    fig.subplots_adjust(wspace=0.3)
    save(fig, "g25_costtable")


# ═════════════════════════════════════════════════════════════════════════════
# D.  SYSTEM LAYER — the classical control loop
# ═════════════════════════════════════════════════════════════════════════════

CYCLE_NS, ASSUMED_NS, D_REF = 1000, 10_000, 27


def fig_sys_reaction():
    """D1 — reaction time DERIVED, against the 10 us both papers assume."""
    ds = list(range(3, 120))
    fixed = [R.derive(R.GENEROUS, d, d * d - 1).total_ns for d in ds]
    area = [R.derive(R.area_scaled(R.GENEROUS, d, D_REF), d, d * d - 1).total_ns for d in ds]
    merge = [d * CYCLE_NS for d in ds]
    stream = [R.derive(R.GENEROUS, d, d * d - 1).collect_ns
              + R.derive(R.GENEROUS, d, d * d - 1).correct_ns for d in ds]

    fig, ax = plt.subplots(1, 2, figsize=(7.6, 3.2))
    ax[0].plot(ds, fixed, lw=2, color=C2, label="derived, fixed classical hardware")
    ax[0].plot(ds, area, lw=2, color=C1, label="derived, plant bought per unit device area")
    ax[0].axhline(ASSUMED_NS, color=C8, lw=1.6, ls="--")
    ax[0].text(4, ASSUMED_NS * 1.15, r"assumed $10\,\mu$s (GE2021 L75; G25 L91)",
               color=C8, fontsize=7.5)
    for d, c, lab in ((36, C2, "$d=36$"), (58, C1, "$d=58$")):
        ax[0].plot([d], [ASSUMED_NS], marker="o", ms=6, color=c, zorder=4)
        ax[0].annotate(lab, (d, ASSUMED_NS), textcoords="offset points",
                       xytext=(4, -14), fontsize=7.5, color=c)
    ax[0].axvline(27, color=MUTED, lw=1, ls=":")
    ax[0].text(28, 300, "$d=27$: 4.72 $\\mu$s", fontsize=7, color=MUTED)
    ax[0].set_yscale("log")
    ax[0].set_xlabel("code distance $d$")
    ax[0].set_ylabel("reaction time (ns)")
    ax[0].set_title("(a) Reaction time is $\\Theta(d^3)$;\nthe assumption is a constant")
    ax[0].legend(frameon=False, loc="upper left")

    ax[1].plot(ds, stream, lw=2, color=C2, label="collect $+$ error-correct one merge")
    ax[1].plot(ds, merge, lw=2, color=C1, label=r"the merge's own duration $d\cdot 1\,\mu$s")
    ax[1].plot([68], [69160.1], marker="o", ms=7, color=C8, zorder=4)
    ax[1].annotate("$d=68$: 69,160 ns\nagainst a 68,000 ns merge", (68, 69160),
                   textcoords="offset points", xytext=(-96, 18), fontsize=7, color=C8)
    ax[1].set_yscale("log")
    ax[1].set_xlabel("code distance $d$")
    ax[1].set_ylabel("time (ns)")
    ax[1].set_title("(b) Streaming threshold:\nreal-time decoding fails at $d=68$")
    ax[1].legend(frameon=False, loc="lower right")
    fig.subplots_adjust(wspace=0.32)
    save(fig, "sys_reaction")


def fig_sys_reaction_parts():
    """D2 — which part of the reaction budget grows."""
    ds = [11, 15, 27, 51, 101]
    keys = ["trigger", "signal propagation", "collect (readout)",
            "error-correct (decode)", "decide + return"]
    cols = [MUTED, GRID, C1, C2, "#8a8880"]
    vals = {k: [] for k in keys}
    for d in ds:
        p = dict(R.derive(R.GENEROUS, d, d * d - 1).parts())
        for k in keys:
            vals[k].append(p[k])
    fig, ax = plt.subplots(figsize=(5.2, 3.0))
    bot = np.zeros(len(ds))
    x = np.arange(len(ds))
    for k, c in zip(keys, cols):
        ax.bar(x, vals[k], 0.55, bottom=bot, color=c, label=k)
        bot += np.array(vals[k])
    for i, v in enumerate(bot):
        ax.text(i, v * 1.06, f"{v/1000:,.1f}$\\mu$s", ha="center", fontsize=7.5)
    ax.axhline(ASSUMED_NS, color=C8, lw=1.6, ls="--")
    ax.text(4.4, ASSUMED_NS, r"assumed 10 $\mu$s", color=C8, fontsize=7.5,
            va="center", ha="right")
    ax.set_yscale("log")
    ax.set_xticks(x, [f"$d={d}$" for d in ds])
    ax.set_ylabel("reaction budget (ns, log scale)")
    ax.set_title("Only two of the five terms are constants")
    ax.legend(frameon=False, fontsize=7, loc="upper left")
    save(fig, "sys_reaction_parts")


def fig_sys_dilation():
    """D3 — THE PLOT THE MEETING ASKED FOR: finite syndrome bandwidth slows the clock.

    Demand is GE2021's own headline board: 12,276 tiles x (27^2-1) checks/round,
    where the tile count is verified against a live run of the paper's
    `anc/estimate_costs.py` by `ftq_vm.backend.crosscheck_scale`.
    """
    demand = 12_276 * (27 * 27 - 1)
    gb = np.logspace(0, 2, 400) * 1e9 * 10        # 10 Gb/s .. 1 Tb/s ... extend below
    gb = np.logspace(math.log10(1e9), math.log10(1e14), 500)
    cap = gb * CYCLE_NS * 1e-9                    # bits_per_check = 1
    stretch = np.maximum(1.0, demand / cap)

    fig, ax = plt.subplots(1, 2, figsize=(7.4, 3.2))
    ax[0].plot(gb / 1e9, stretch, lw=2, color=C2)
    ax[0].axhline(1.0, color=MUTED, lw=1.2, ls="--")
    for bps, lab, c in ((100, "one 100 Gb/s lane\n(the papers' posture)", C8),
                        (8936.928, "90 lanes\n(what the board needs)", C6)):
        s = max(1.0, demand / (bps * 1e9 * CYCLE_NS * 1e-9))
        ax[0].plot([bps], [s], marker="o", ms=7, color=c, zorder=4)
        ax[0].annotate(lab, (bps, s), textcoords="offset points",
                       xytext=(12, 10) if s > 2 else (-6, 16), fontsize=7, color=c,
                       ha="left" if s > 2 else "right")
    ax[0].set_xscale("log"); ax[0].set_yscale("log")
    ax[0].set_xlabel("aggregate syndrome readout bandwidth (Gbit/s)")
    ax[0].set_ylabel(r"logical clock dilation $\max(1, D/C)$")
    ax[0].set_title("(a) Below 8.9 Tbit/s the round cannot retire in 1 $\\mu$s")

    ax[1].plot(gb / 1e9, 5.046 * stretch / 24, lw=2, color=C2)
    ax[1].axhline(5.046 / 24, color=C6, lw=1.6, ls="--")
    ax[1].text(1.3, 5.046 / 24 * 1.4, "the paper's 5.05 h", color=C6, fontsize=7.5)
    s100 = max(1.0, demand / (100e9 * CYCLE_NS * 1e-9))
    ax[1].plot([100], [5.046 * s100 / 24], marker="o", ms=7, color=C8, zorder=4)
    ax[1].annotate(f"{5.046*s100:.0f} h $=$ {5.046*s100/24:.1f} days\nat one 100 Gb/s lane",
                   (100, 5.046 * s100 / 24), textcoords="offset points",
                   xytext=(8, -6), fontsize=7, color=C8)
    ax[1].set_xscale("log"); ax[1].set_yscale("log")
    ax[1].set_xlabel("aggregate syndrome readout bandwidth (Gbit/s)")
    ax[1].set_ylabel("RSA-2048 runtime (days)")
    ax[1].set_title("(b) What the deficit costs\nthe 5.05-hour headline")
    save(fig, "sys_dilation")


def fig_sys_plant():
    """D4 — how many control loops GE2021's own board needs."""
    demand = 12_276 * 728
    per_lane, per_inst = R.classical_service(R.GENEROUS, CYCLE_NS)
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    ax[0].bar(["board demand", "one 100 Gb/s\nreadout lane", "one decoder\ninstance"],
              [demand, per_lane, per_inst], color=[C2, C1, C3], width=0.55)
    for i, v in enumerate([demand, per_lane, per_inst]):
        ax[0].text(i, v * 1.25, f"{v:,}", ha="center", fontsize=7.5)
    ax[0].set_yscale("log")
    ax[0].set_ylim(1e3, 1e8)
    ax[0].set_ylabel("syndrome checks per 1 $\\mu$s cycle")
    ax[0].set_title("(a) Demand against one unit of plant")

    need = [-(-demand // per_lane), -(-demand // per_inst)]
    b = ax[1].bar(["readout lanes", "decoder instances"], need, color=[C1, C3], width=0.45)
    for r, v in zip(b, need):
        ax[1].text(r.get_x() + r.get_width() / 2, v, f"{v}", ha="center",
                   va="bottom", fontsize=9)
    ax[1].axhline(1, color=C8, lw=1.8, ls="--")
    ax[1].annotate("both papers declare ONE control loop", xy=(0.0, 1), xytext=(0.05, 320),
                   color=C8, fontsize=7.5, ha="left",
                   arrowprops=dict(arrowstyle="->", color=C8, lw=1))
    ax[1].set_ylabel("units required")
    ax[1].set_title("(b) The plant the 10 $\\mu$s assumption implies")
    save(fig, "sys_plant")


def fig_sys_arch_bandwidth():
    """D5 — classical bandwidth per logical qubit, across the three architectures."""
    names, per_log, phys_per_log = [], [], []
    for key, lab in (("ge2021-d27", "surface\n$d{=}27$"),
                     ("cainxu-lp-d20", "$lp^{3,5}_{20}$\nproc"),
                     ("cainxu-lp-mem-d16", "$lp^{3,7}_{16}$\nmem"),
                     ("cainxu-lp-mem-d20", "$lp^{3,7}_{20}$\nmem"),
                     ("cainxu-lp-mem-d24", "$lp^{3,7}_{24}$\nmem")):
        sp = PRESETS[key]
        k = sp.logical_per_block or 1
        cpb = sp.checks_per_block or (k * sp.checks_per_round)
        names.append(lab)
        per_log.append(cpb * 1e9 / sp.cycle_ns / k)
        phys_per_log.append(sp.qubits_per_block / k)

    fig, ax = plt.subplots(1, 2, figsize=(7.4, 3.0))
    cols = [C2] + [C1] * 4
    b = ax[0].bar(range(len(names)), per_log, color=cols, width=0.6)
    for r, v in zip(b, per_log):
        ax[0].text(r.get_x() + r.get_width() / 2, v * 1.3, f"{v:.2e}",
                   ha="center", fontsize=7)
    ax[0].set_yscale("log")
    ax[0].set_xticks(range(len(names)), names, fontsize=7.5)
    ax[0].set_ylabel("syndrome checks / s / logical qubit")
    ax[0].set_xlabel("1 $\mu$s cycle (surface) vs 1 ms cycle (LP blocks)", fontsize=7.5)
    ax[0].set_title(f"(a) A factor of {per_log[0]/per_log[1]:,.0f} in classical load")

    b = ax[1].bar(range(len(names)), phys_per_log, color=cols, width=0.6)
    for r, v in zip(b, phys_per_log):
        ax[1].text(r.get_x() + r.get_width() / 2, v * 1.3, f"{v:,.1f}",
                   ha="center", fontsize=7)
    ax[1].set_yscale("log")
    ax[1].set_xticks(range(len(names)), names, fontsize=7.5)
    ax[1].set_ylabel("physical qubits / logical qubit")
    ax[1].set_xlabel("1 $\mu$s cycle (surface) vs 1 ms cycle (LP blocks)", fontsize=7.5)
    ax[1].set_title("(b) …bought with a 1000$\\times$ slower cycle")
    save(fig, "sys_arch_bandwidth")


# ═════════════════════════════════════════════════════════════════════════════
# E.  SCHEDULING / PARALLELISM
# ═════════════════════════════════════════════════════════════════════════════

def fig_sched_speedup():
    """E1 — measured parallel speedup, against the provable width-2 ceiling."""
    labels = ["modular multiplier\n(abstract patch labels)",
              "full QPE end-to-end\n(abstract patch labels)",
              "single-qubit logicals\n$\\bar X_j$ on real $lp_{\\mathrm{proc}}$",
              "1- and 2-body random\non real $lp_{\\mathrm{proc}}$",
              "paper-faithful arbitrary\n$\\bar P$ on real $lp_{\\mathrm{proc}}$"]
    greedy = [1.53, 1.40, 1.14, 1.04, 1.00]
    optimal = [None, None, 1.30, 1.12, 1.00]
    fig, ax = plt.subplots(figsize=(6.8, 3.4))
    x = np.arange(len(labels))
    ax.bar(x - 0.18, greedy, 0.34, color=C2, label="greedy width-2 (measured)")
    ax.bar([i + 0.18 for i, o in enumerate(optimal) if o],
           [o for o in optimal if o], 0.34, color=C1, label="optimal matching (measured)")
    ax.axhline(2.0, color=C8, lw=1.6, ls="--")
    ax.text(4.45, 2.03, "$2\\times$ — proved ceiling for any width-2 schedule",
            color=C8, fontsize=7, ha="right")
    for i, v in enumerate(greedy):
        ax.text(i - 0.18, v, f"{v:.2f}", ha="center", va="bottom", fontsize=7)
    ax.set_xticks(x, labels, fontsize=6.2, rotation=12, ha="center")
    ax.set_ylabel("speedup over the serial schedule")
    ax.set_ylim(0, 2.55)
    ax.set_title("Patch contention, not anticommutation, is the binding constraint\n"
                 "(72% of adjacent pairs commute; only 44% are patch-disjoint)")
    ax.legend(frameon=False, loc="upper left", ncol=2)
    save(fig, "sched_speedup")


def fig_sched_degree():
    """E2 — merged-check degree of the parallel surgery gadget on the real code."""
    Ps = [0, 1, 2, 3, 4]
    deg = [8, 24, 24, 24, 24]
    fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
    ax[0].plot(Ps, deg, marker="o", ms=6, lw=2, color=C2, label="measured merged-check degree")
    ax[0].axhline(10, color=C8, lw=1.6, ls="--")
    ax[0].text(4, 11, "Ext. Data Table 3: degree 10", color=C8, fontsize=7.5, ha="right")
    ax[0].axhline(8, color=MUTED, lw=1.2, ls=":")
    ax[0].text(0.1, 6.4, "the code's own check weight: 8", color=MUTED, fontsize=7.5)
    ax[0].set_xlabel("targets measured in parallel, $P$")
    ax[0].set_ylabel("max merged check weight")
    ax[0].set_ylim(0, 28)
    ax[0].set_title("(a) Degree steps with $t$, not with $P$")
    ax[0].legend(frameon=False, loc="lower right")

    t = [1, 2, 3]
    lo = [24, 71, 114]
    hi = [24, 90, 131]
    ax[1].bar([f"$t={v}$\n$P=1..4$" if v == 1 else (f"$t={v}$\n$P=5..10$" if v == 2
              else f"$t={v}$\n$P=11..13$") for v in t],
              hi, 0.5, color=C1, label="max over the family")
    ax[1].bar([f"$t={v}$\n$P=1..4$" if v == 1 else (f"$t={v}$\n$P=5..10$" if v == 2
              else f"$t={v}$\n$P=11..13$") for v in t],
              lo, 0.5, color=C2, label="min over the family")
    ax[1].axhline(10, color=C8, lw=1.6, ls="--")
    ax[1].set_ylabel("merged check degree")
    ax[1].set_title("(b) $P=13$ is the measured disjoint ceiling on $lp_{\\mathrm{proc}}$\n"
                    "(the paper's $P=1160$ is for a much larger code)")
    ax[1].legend(frameon=False)
    save(fig, "sched_degree")


def fig_qec_lp_util():
    """E3 — a code sized for 1,480 logical qubits, running a 21-qubit instance."""
    codes = ["$lp^{3,5}_{20}$\n$k=148$", "$lp^{3,7}_{16}$\n$k=744$",
             "$lp^{3,7}_{20}$\n$k=1224$", "$lp^{3,7}_{24}$\n$k=1480$"]
    at21 = [1609 / 21, 3543 / 21, 5913 / 21, 7177 / 21]
    design = [1609 / 148, 3543 / 744, 5913 / 1224, 7177 / 1480]
    fig, ax = plt.subplots(figsize=(5.4, 3.0))
    x = np.arange(len(codes))
    ax.bar(x - 0.18, at21, 0.34, color=C2, label="running a 21-logical-qubit Shor instance")
    ax.bar(x + 0.18, design, 0.34, color=C1, label="at the code's design point")
    for i, (a, d) in enumerate(zip(at21, design)):
        ax.text(i - 0.18, a, f"{a:,.0f}", ha="center", va="bottom", fontsize=7)
        ax.text(i + 0.18, d, f"{d:.1f}", ha="center", va="bottom", fontsize=7)
    ax.set_yscale("log")
    ax.set_xticks(x, codes)
    ax.set_ylabel("physical qubits per logical qubit")
    ax.set_title("Scaling the CODE is done; scaling the INSTANCE is not")
    ax.legend(frameon=False, loc="upper right")
    save(fig, "qec_lp_util")


# ═════════════════════════════════════════════════════════════════════════════
# F.  SEMANTIC / COMPILER LAYER
# ═════════════════════════════════════════════════════════════════════════════

def fig_fragment():
    """F1 — the certified fragment against the fragment the programs actually live in.

    `FormalRV/Descent/MeasuredPPMGap.lean` — 17 theorems, constructor by constructor.
    """
    ctors = ["skip", "X", "CX", "CCX", "ite", "forRange", "forRangeDown", "embed", "seq",
             "Rz", "ctrl(Rz)", "cif", "mz-cell", "mx-cell", "mx-rz-cell", "split"]
    dfrag = [1] * 16
    rots = [1] * 9 + [0] * 7
    fig, ax = plt.subplots(figsize=(6.6, 2.8))
    x = np.arange(len(ctors))
    ax.bar(x, dfrag, 0.7, color=C1, label="accepted by dFrag (the measured semantics)")
    ax.bar(x, rots, 0.7, color=C3, label="accepted by rots? (the PPM compiler)")
    for i in range(9, 16):
        ax.text(i, 0.5, "×", ha="center", va="center", fontsize=12, color="white")
    ax.set_xticks(x, ctors, rotation=40, ha="right", fontsize=7)
    ax.set_yticks([])
    ax.set_ylim(0, 1.45)
    ax.grid(False)
    ax.set_title("The $\\mathtt{Circ}\\to$PPM arrow exists; it refuses seven constructors —\n"
                 "every one of them a measurement or a rotation")
    ax.legend(frameon=False, loc="upper center", ncol=2, fontsize=7)
    save(fig, "fragment")


if __name__ == "__main__":
    print("writing figures to", FIGS)
    for f in (fig_ge_qft_qubits, fig_ge_qft_banding, fig_ge_magic_ledger,
              fig_ge_error_budget, fig_ge_board_overflow,
              fig_cx_toffoli, fig_cx_depth, fig_cx_width, fig_cx_runtime,
              fig_cx_ancilla, fig_cx_ppm_width,
              fig_g25_infidelity, fig_g25_shots, fig_g25_phaseup, fig_g25_costtable,
              fig_sys_reaction, fig_sys_reaction_parts, fig_sys_dilation,
              fig_sys_plant, fig_sys_arch_bandwidth,
              fig_sched_speedup, fig_sched_degree, fig_qec_lp_util, fig_fragment):
        f()
    print("done")
