"""Generate the four FormalRV PNAS figure designs and their source-data tables.

The plots intentionally separate three kinds of quantity:

* paper claims (transcribed from the local paper sources),
* values reproduced or proved in the FormalRV repository, and
* conditional scenario mappings introduced for the figure design.

Run from the repository root with:

    python docs/figures/pnas_submission/generate_figures.py

The script writes SVG and 300 dpi PNG figures beside itself.  It imports the
repository's reaction-time and factory-geometry implementations, so the distance
sweeps cannot silently drift from the executable system model.
"""

from __future__ import annotations

import csv
import json
import math
import subprocess
import sys
import textwrap
from collections import defaultdict
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
from matplotlib.colors import LogNorm
from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

# Color-blind-safe Okabe-Ito-derived palette.
BLUE = "#0072B2"
SKY = "#56B4E9"
GREEN = "#009E73"
ORANGE = "#E69F00"
RED = "#D55E00"
PURPLE = "#CC79A7"
GRAY = "#666666"
LIGHT_GRAY = "#E9ECEF"
INK = "#182026"


def set_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9.0,
            "axes.titlesize": 11.0,
            "axes.labelsize": 9.5,
            "axes.edgecolor": "#4C566A",
            "axes.linewidth": 0.8,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "xtick.labelsize": 8.3,
            "ytick.labelsize": 8.3,
            "legend.fontsize": 8.0,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.facecolor": "white",
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.08,
            "svg.fonttype": "none",
        }
    )


def panel_label(ax: plt.Axes, label: str) -> None:
    ax.text(
        -0.10,
        1.04,
        label,
        transform=ax.transAxes,
        fontsize=12,
        fontweight="bold",
        va="top",
    )


def save_figure(fig: plt.Figure, stem: str) -> None:
    fig.savefig(HERE / f"{stem}.svg")
    fig.savefig(HERE / f"{stem}.png", dpi=300)
    plt.close(fig)


def write_csv(name: str, fieldnames: list[str], rows: list[dict]) -> None:
    with (HERE / name).open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)


def git_head() -> str:
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()


# ---------------------------------------------------------------------------
# Figure 1: paper -> checked formalization -> disclosed residual gap
# ---------------------------------------------------------------------------


FIG1_ROWS = [
    {
        "paper": "Cain–Xu 2026",
        "claim": "97 d, ≈102k physical qubits\n(time-efficient RSA-2048 point)",
        "checked": (
            "3 adder claims confirmed\n"
            "6 surrounding gaps quantified\n"
            "max-charity: 159 d; measured: 582 d\n"
            "ancilla correction: ≈109k qubits"
        ),
        "gap": (
            "Paper does not specify a concrete circuit/ISA.\n"
            "QCLA count, lookup depth, and ancilla bridge\n"
            "require explicit implementation assumptions."
        ),
        "status": "6 quantified gaps",
    },
    {
        "paper": "Gidney–Ekerå 2021",
        "claim": "≈8 h, ≈20M physical qubits\n(RSA-2048)",
        "checked": (
            "Paper board reproduced: 19.249M qubits\n"
            "FormalRV full vanilla layout: 25.071M (+30%)\n"
            "8-layer audit: 1 unconditional; 2 named"
        ),
        "gap": (
            "5/8 layers open or not faithful.\n"
            "Correctness and paper-matching resource counts\n"
            "still ride different circuit objects."
        ),
        "status": "1 proven · 2 named · 5 open",
    },
    {
        "paper": "Gidney 2025",
        "claim": "<7 d, <1M physical qubits\n(RSA-2048)",
        "checked": (
            "Arithmetic-only tally: 897,864 qubits\n"
            "6.777B vs 6.5B Toffolis (+4.3%)\n"
            "8-stage audit: 2 named assumptions"
        ),
        "gap": (
            "6/8 stages open. Deferred X-measurement +\n"
            "phaseup schedule is not representable in the\n"
            "current gate algebra; QEC survival is absent."
        ),
        "status": "0 proven · 2 named · 6 open",
    },
]


def add_round_box(
    ax: plt.Axes,
    xy: tuple[float, float],
    width: float,
    height: float,
    face: str,
    edge: str,
    text: str,
    fontsize: float = 8.2,
    weight: str = "normal",
) -> None:
    x, y = xy
    patch = FancyBboxPatch(
        (x, y),
        width,
        height,
        boxstyle="round,pad=0.012,rounding_size=0.018",
        facecolor=face,
        edgecolor=edge,
        linewidth=1.0,
    )
    ax.add_patch(patch)
    ax.text(
        x + 0.018,
        y + height / 2,
        text,
        fontsize=fontsize,
        color=INK,
        va="center",
        ha="left",
        linespacing=1.25,
        fontweight=weight,
    )


def figure1() -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(10.0, 4.9), gridspec_kw={"width_ratios": [1.35, 1.0]})
    fig.subplots_adjust(wspace=0.34)
    panel_label(ax0, "A")
    panel_label(ax1, "B")

    metrics = [
        ("Cain–Xu runtime\nmeasured / paper", 582 / 97, BLUE),
        ("Cain–Xu Toffolis\nmeasured / inherited", 13.8 / 2.733, BLUE),
        ("Cain–Xu runtime\nmax-charity / paper", 159 / 97, BLUE),
        ("GE2021 qubits\nfull layout / paper board", 25_070_752 / 19_248_768, GREEN),
        ("Cain–Xu qubits\ncorrected / paper", 109 / 102, BLUE),
        ("Gidney25 Toffolis\nreproduced / paper", 6_777_242_100 / 6_500_000_000, PURPLE),
        ("Gidney25 qubit tally\nactual / <1M cap", 897_864 / 1_000_000, PURPLE),
    ]
    labels = [m[0] for m in metrics][::-1]
    values = np.array([m[1] for m in metrics][::-1])
    colors = [m[2] for m in metrics][::-1]
    y = np.arange(len(metrics))
    ax0.hlines(y, 1, values, color=colors, linewidth=3.0, alpha=0.72)
    ax0.scatter(values, y, s=52, color=colors, zorder=3)
    ax0.axvline(1, color=INK, linewidth=1.0, linestyle="--")
    ax0.set_xscale("log")
    ax0.set_xlim(0.80, 7.2)
    ax0.set_xticks([1, 1.5, 2, 3, 5, 7])
    ax0.xaxis.set_major_formatter(FuncFormatter(lambda v, _p: f"{v:g}×"))
    ax0.xaxis.set_minor_formatter(NullFormatter())
    ax0.set_yticks(y, labels)
    ax0.set_xlabel("FormalRV value / paper value")
    ax0.set_title("Quantified headline deltas", loc="left")
    ax0.grid(axis="x", color=LIGHT_GRAY, linewidth=0.8)
    for yy, value in zip(y, values):
        ax0.text(value * 1.04, yy, f"{value:.2f}×", va="center", fontsize=8.0, color=INK)

    papers = ["Cain–Xu 2026", "GE2021", "Gidney 2025"]
    confirmed = np.array([3, 1, 0])
    named = np.array([0, 2, 2])
    open_gap = np.array([6, 5, 6])
    yy = np.arange(3)
    ax1.barh(yy, confirmed, color=GREEN, label="confirmed / unconditional")
    ax1.barh(yy, named, left=confirmed, color=ORANGE, label="named / conditional")
    ax1.barh(yy, open_gap, left=confirmed + named, color=RED, label="open / quantified gap")
    ax1.set_yticks(yy, papers)
    ax1.invert_yaxis()
    ax1.set_xlabel("audited items (paper-specific units)")
    ax1.set_title("Formalization status counts", loc="left")
    ax1.grid(axis="x", color=LIGHT_GRAY, linewidth=0.8)
    ax1.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.0, -0.16))
    for i in range(3):
        if confirmed[i]:
            ax1.text(confirmed[i] / 2, i, str(confirmed[i]), ha="center", va="center", color="white", fontweight="bold")
        if named[i]:
            ax1.text(confirmed[i] + named[i] / 2, i, str(named[i]), ha="center", va="center", color=INK, fontweight="bold")
        ax1.text(confirmed[i] + named[i] + open_gap[i] / 2, i, str(open_gap[i]), ha="center", va="center", color="white", fontweight="bold")

    fig.suptitle("Figure 1 — quantified gaps between paper headlines and formalized objects", fontsize=12, fontweight="bold", y=1.02)
    save_figure(fig, "figure1_formalization_gap_map")

    quantitative_rows = [
        {"metric": label.replace("\n", " "), "formalrv_over_paper": value, "paper": "Cain-Xu 2026" if color == BLUE else ("GE2021" if color == GREEN else "Gidney 2025")}
        for label, value, color in metrics
    ]
    write_csv("figure1_quantitative_gaps.csv", ["paper", "metric", "formalrv_over_paper"], quantitative_rows)
    write_csv(
        "figure1_gap_map.csv",
        ["paper", "paper_claim", "formalrv_checked", "remaining_gap", "audit_status"],
        [
            {
                "paper": r["paper"],
                "paper_claim": r["claim"].replace("\n", " "),
                "formalrv_checked": r["checked"].replace("\n", " "),
                "remaining_gap": r["gap"].replace("\n", " "),
                "audit_status": r["status"],
            }
            for r in FIG1_ROWS
        ],
    )


# ---------------------------------------------------------------------------
# Figure 2 and Figure 3: executable system-response / distance sweep
# ---------------------------------------------------------------------------


def system_rows() -> list[dict]:
    from ftq_vm.backend.factory_geometry import ccz_latency_cycles, ccz_tiles
    from ftq_vm.backend.reaction import GENEROUS, area_scaled, derive

    out: list[dict] = []
    for d in range(11, 152):
        fixed = derive(GENEROUS, d, d * d - 1)
        scaled = derive(area_scaled(GENEROUS, d, 27), d, d * d - 1)
        latency = ccz_latency_cycles(d)
        factories = 28
        hold_us = float(d)  # 1 us code cycle
        magic_us = float(math.ceil(latency / factories))
        fixed_us = fixed.total_ns / 1000.0
        scaled_us = scaled.total_ns / 1000.0
        floor_fixed = max(hold_us, fixed_us, magic_us)
        floor_scaled = max(hold_us, scaled_us, magic_us)

        paper_tiles = 6_534 + 3_194 + factories * ccz_tiles(d)
        formalrv_tiles = 10_247 + 3_194 + factories * ccz_tiles(d)
        qubits_per_tile = 2 * (d + 1) ** 2
        out.append(
            {
                "distance": d,
                "cycle_us": 1.0,
                "checks_per_round": d * d - 1,
                "checks_per_merge": fixed.checks,
                "reaction_fixed_us": fixed_us,
                "reaction_area_scaled_us": scaled_us,
                "logical_hold_us": hold_us,
                "ccz_latency_cycles": latency,
                "factory_count": factories,
                "magic_delivery_us": magic_us,
                "response_floor_fixed_us": floor_fixed,
                "response_floor_area_scaled_us": floor_scaled,
                "ccz_factory_tiles_each": ccz_tiles(d),
                "paper_workload_tiles": paper_tiles,
                "formalrv_vanilla_tiles": formalrv_tiles,
                "paper_workload_physical_qubits": paper_tiles * qubits_per_tile,
                "formalrv_vanilla_physical_qubits": formalrv_tiles * qubits_per_tile,
            }
        )
    return out


def figure2(rows: list[dict]) -> None:
    distances = np.array([r["distance"] for r in rows])
    logical = np.array([r["logical_hold_us"] for r in rows])
    classical = np.array([r["reaction_fixed_us"] for r in rows])
    magic = np.array([r["magic_delivery_us"] for r in rows])
    response = np.array([r["response_floor_fixed_us"] for r in rows])

    fig, (ax0, ax1, ax2) = plt.subplots(1, 3, figsize=(11.5, 4.15), gridspec_kw={"width_ratios": [1.05, 1.0, 1.0]})
    fig.subplots_adjust(wspace=0.43)
    panel_label(ax0, "A")
    panel_label(ax1, "B")
    panel_label(ax2, "C")

    ax0.plot(distances, logical, color=BLUE, linewidth=2.0, label="logical hold")
    ax0.plot(distances, classical, color=ORANGE, linewidth=2.0, label="classical loop")
    ax0.plot(distances, magic, color=PURPLE, linewidth=2.0, label="CCZ delivery, F=28")
    ax0.plot(distances, response, color=GREEN, linewidth=2.7, label="system response floor")
    ax0.axhline(10, color=RED, linestyle="--", linewidth=1.0, label="10 µs assumption")
    ax0.set_yscale("log")
    ax0.set_xlabel("distance d")
    ax0.set_ylabel("microseconds")
    ax0.set_title("Bottleneck versus distance", loc="left")
    ax0.grid(which="both", color=LIGHT_GRAY, linewidth=0.7)
    ax0.legend(frameon=False, loc="upper left")

    from ftq_vm.backend.factory_geometry import ccz_latency_cycles
    from ftq_vm.backend.reaction import GENEROUS, derive

    factory_values = np.arange(1, 129)
    distance_values = np.arange(11, 152)
    floor_df = np.zeros((len(factory_values), len(distance_values)))
    df_rows: list[dict] = []
    for i, factories in enumerate(factory_values):
        for j, d in enumerate(distance_values):
            reaction_us = derive(GENEROUS, int(d), int(d * d - 1)).total_ns / 1000.0
            value = max(float(d), reaction_us, float(math.ceil(ccz_latency_cycles(int(d)) / factories)))
            floor_df[i, j] = value
            df_rows.append({"distance": int(d), "factory_count": int(factories), "response_floor_us": value})
    mesh1 = ax1.pcolormesh(distance_values, factory_values, floor_df, shading="auto", cmap="viridis", norm=LogNorm(vmin=10, vmax=float(floor_df.max())))
    ax1.set_yscale("log", base=2)
    ax1.set_yticks([1, 2, 4, 8, 16, 32, 64, 128])
    ax1.yaxis.set_major_formatter(FuncFormatter(lambda v, _p: f"{int(v)}"))
    ax1.scatter([27], [28], color="white", edgecolor=INK, linewidth=0.8, s=34, zorder=5)
    ax1.set_xlabel("distance d")
    ax1.set_ylabel("CCZ factories F")
    ax1.set_title("Distance × factory count", loc="left")
    cb1 = fig.colorbar(mesh1, ax=ax1, pad=0.02)
    cb1.set_label("µs")

    bandwidths = np.geomspace(1, 1000, 100)  # Gbit/s
    decoders = np.geomspace(0.1, 100, 100)  # billion checks/s
    checks = 2 * 27 * (27**2 - 1)
    floor_bd = np.zeros((len(decoders), len(bandwidths)))
    bd_rows: list[dict] = []
    for i, decoder_g in enumerate(decoders):
        for j, bandwidth_g in enumerate(bandwidths):
            classical_us = 0.4 + checks / (bandwidth_g * 1000.0) + checks / (decoder_g * 1000.0)
            value = max(27.0, 5.0, classical_us)
            floor_bd[i, j] = value
            bd_rows.append({"distance": 27, "factory_count": 28, "readout_gbit_s": bandwidth_g, "decoder_gchecks_s": decoder_g, "response_floor_us": value})
    mesh2 = ax2.pcolormesh(bandwidths, decoders, floor_bd, shading="auto", cmap="magma", norm=LogNorm(vmin=27, vmax=float(floor_bd.max())))
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.scatter([100], [10], color="white", edgecolor=INK, linewidth=0.8, s=34, zorder=5)
    ax2.set_xlabel("readout bandwidth (Gbit/s)")
    ax2.set_ylabel("decoder service (10⁹ checks/s)")
    ax2.set_title("Bandwidth × decoding at d=27", loc="left")
    cb2 = fig.colorbar(mesh2, ax=ax2, pad=0.02)
    cb2.set_label("µs")

    fig.suptitle("Figure 2 — measured system-response surface", fontsize=12, fontweight="bold", y=1.02)
    save_figure(fig, "figure2_system_response_mapping")
    write_csv("figure2_distance_factory_sweep.csv", ["distance", "factory_count", "response_floor_us"], df_rows)
    write_csv("figure2_bandwidth_decoder_sweep.csv", ["distance", "factory_count", "readout_gbit_s", "decoder_gchecks_s", "response_floor_us"], bd_rows)


def figure3(rows: list[dict]) -> None:
    distances = np.array([r["distance"] for r in rows])
    fixed_floor = np.array([r["response_floor_fixed_us"] for r in rows])
    scaled_floor = np.array([r["response_floor_area_scaled_us"] for r in rows])
    paper_qubits = np.array([r["paper_workload_physical_qubits"] for r in rows])
    formalrv_qubits = np.array([r["formalrv_vanilla_physical_qubits"] for r in rows])

    i27 = int(np.where(distances == 27)[0][0])
    # Live Library/1905.09749/source/anc/estimate_costs.py result, cross-checked
    # by ftq_vm.backend.crosscheck_scale at d=27.
    baseline_hours = 5.05
    time_fixed = baseline_hours * fixed_floor / fixed_floor[i27]
    time_scaled = baseline_hours * scaled_floor / scaled_floor[i27]

    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(10.0, 4.7))
    fig.subplots_adjust(wspace=0.30)
    panel_label(ax0, "A")
    panel_label(ax1, "B")

    ax0.plot(distances, time_fixed, color=RED, linewidth=2.0, label="fixed classical plant")
    ax0.plot(
        distances,
        time_scaled,
        color=BLUE,
        linewidth=2.0,
        label="classical capacity ∝ device area",
    )
    ax0.scatter([27], [baseline_hours], s=45, color=INK, zorder=5)
    for d in [51, 101]:
        i = int(np.where(distances == d)[0][0])
        ax0.scatter([d], [time_fixed[i]], color=RED, s=20, zorder=5)
        ax0.scatter([d], [time_scaled[i]], color=BLUE, s=20, zorder=5)
    ax0.set_xlabel("surface-code distance d")
    ax0.set_ylabel("overall computation time (hours)")
    ax0.set_title("Computation time", loc="left")
    ax0.grid(color=LIGHT_GRAY, linewidth=0.8)
    ax0.legend(loc="upper left", frameon=False)

    ax1.plot(
        distances,
        paper_qubits / 1e6,
        color=GREEN,
        linewidth=2.0,
        label="GE2021 workload (6,534 data tiles)",
    )
    ax1.plot(
        distances,
        formalrv_qubits / 1e6,
        color=PURPLE,
        linewidth=2.0,
        label="FormalRV vanilla (10,247 data tiles)",
    )
    for d, label_y in [(27, 0.0), (51, 0.0), (101, 0.0)]:
        i = int(np.where(distances == d)[0][0])
        ax1.scatter([d], [paper_qubits[i] / 1e6], color=GREEN, s=20, zorder=5)
        ax1.scatter([d], [formalrv_qubits[i] / 1e6], color=PURPLE, s=20, zorder=5)
    ax1.set_xlabel("surface-code distance d")
    ax1.set_ylabel("physical qubits (millions)")
    ax1.set_title("Physical qubits", loc="left")
    ax1.grid(color=LIGHT_GRAY, linewidth=0.8)
    ax1.legend(loc="upper left", frameon=False)

    fig.suptitle(
        "Figure 3 — distance sensitivity",
        fontsize=12,
        fontweight="bold",
        y=1.03,
    )
    save_figure(fig, "figure3_distance_time_qubits")

    export_rows = []
    for r, tf, ts in zip(rows, time_fixed, time_scaled):
        x = dict(r)
        x["ge2021_time_fixed_plant_hours"] = float(tf)
        x["ge2021_time_area_scaled_hours"] = float(ts)
        export_rows.append(x)
    write_csv("figure2_3_distance_sweep.csv", list(export_rows[0]), export_rows)


# ---------------------------------------------------------------------------
# Figure 4: algorithmic success, every valid 4--10 bit input
# ---------------------------------------------------------------------------


def factor_integer(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def phi(n: int) -> int:
    value = n
    for p in factor_integer(n):
        value = value // p * (p - 1)
    return value


def multiplicative_order(a: int, n: int, phi_n: int) -> int:
    r = phi_n
    for p in factor_integer(phi_n):
        while r % p == 0 and pow(a, r // p, n) == 1:
            r //= p
    return r


def is_valid_pnas_input(n: int) -> bool:
    """Odd, composite, and not a prime power (the PNAS Figure 4C domain)."""
    fs = factor_integer(n)
    return n % 2 == 1 and len(fs) >= 2


def circuit_qubits(n: int) -> int:
    """SQIR Shor circuit width: floor(log2(2N^2)) + 4 floor(log2(2N)) + 11."""
    m = (2 * n * n).bit_length() - 1
    data = (2 * n).bit_length() - 1
    return m + 4 * data + 11


def instance_one_shot_lower_bound(n: int) -> float:
    """Average computable Shor lower bound over uniformly chosen 1 <= a < N.

    A nontrivial gcd succeeds immediately.  For coprime a whose order r gives a
    nontrivial square root of one, the QPE term uses (4/pi^2) phi(r)/r: the
    nearest-phase lower bound times the fraction of eigenphases coprime to r.
    This is a lower-bound evaluation, not a Monte Carlo estimate.
    """
    phi_n = phi(n)
    total = 0.0
    for a in range(1, n):
        if math.gcd(a, n) > 1:
            total += 1.0
            continue
        r = multiplicative_order(a, n, phi_n)
        if r % 2 != 0:
            continue
        root = pow(a, r // 2, n)
        if root in (1, n - 1):
            continue
        total += (4.0 / math.pi**2) * (phi(r) / r)
    return total / (n - 1)


def certified_factoring_floor(n: int) -> float:
    return 2.0 * math.exp(-2.0) / (math.pi**2 * math.floor(math.log2(n)) ** 4)


def success_rows() -> list[dict]:
    rows: list[dict] = []
    for bits in range(4, 11):
        for n in range(2 ** (bits - 1), 2**bits):
            if not is_valid_pnas_input(n):
                continue
            p = instance_one_shot_lower_bound(n)
            shots99 = math.ceil(math.log(0.01) / math.log1p(-p))
            rows.append(
                {
                    "N": n,
                    "input_bits": bits,
                    "circuit_logical_qubits": circuit_qubits(n),
                    "instance_one_shot_lower_bound": p,
                    "certified_universal_factoring_floor": certified_factoring_floor(n),
                    "shots_for_99pct_from_instance_bound": shots99,
                }
            )
    return rows


def aggregate_success(rows: list[dict]) -> list[dict]:
    grouped: dict[int, list[dict]] = defaultdict(list)
    for row in rows:
        grouped[int(row["input_bits"])].append(row)
    out = []
    for bits in sorted(grouped):
        group = grouped[bits]
        ps = np.array([float(x["instance_one_shot_lower_bound"]) for x in group])
        qs = np.array([int(x["circuit_logical_qubits"]) for x in group])
        out.append(
            {
                "input_bits": bits,
                "valid_input_count": len(group),
                "qubits_min": int(qs.min()),
                "qubits_median": float(np.median(qs)),
                "qubits_max": int(qs.max()),
                "success_min": float(ps.min()),
                "success_median": float(np.median(ps)),
                "success_mean": float(ps.mean()),
                "success_max": float(ps.max()),
            }
        )
    return out


def figure4(rows: list[dict], summary: list[dict]) -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(10.0, 4.75))
    fig.subplots_adjust(wspace=0.31)
    panel_label(ax0, "A")
    panel_label(ax1, "B")

    # Every valid input is shown faintly; the band is min-to-max by input size.
    ax0.scatter(
        [r["circuit_logical_qubits"] for r in rows],
        [r["instance_one_shot_lower_bound"] for r in rows],
        s=9,
        color=SKY,
        alpha=0.28,
        edgecolors="none",
        label="each valid N",
    )
    x = np.array([s["qubits_median"] for s in summary])
    lo = np.array([s["success_min"] for s in summary])
    med = np.array([s["success_median"] for s in summary])
    hi = np.array([s["success_max"] for s in summary])
    ax0.fill_between(x, lo, hi, color=BLUE, alpha=0.18, label="min–max by input size")
    ax0.plot(x, med, color=BLUE, marker="o", linewidth=2.0, label="median lower bound")
    ax0.set_xlabel("logical circuit qubits")
    ax0.set_ylabel("one-shot algorithmic success lower bound")
    ax0.set_ylim(0, 0.64)
    ax0.grid(color=LIGHT_GRAY, linewidth=0.8)
    ax0.set_title("PNAS-style instance sweep (all valid 4–10-bit N)", loc="left")
    ax0.legend(frameon=False, loc="upper right")
    for s in summary:
        ax0.text(
            s["qubits_median"],
            s["success_max"] + 0.018,
            str(s["input_bits"]),
            ha="center",
            fontsize=7.2,
            color=GRAY,
        )
    ax0.text(0.02, 0.96, "labels = input bits", transform=ax0.transAxes, va="top", fontsize=7.5, color=GRAY)

    # Certified universal floor, extended to cryptographic sizes.
    n_floor = np.arange(3, 2049, dtype=float)  # floor(log2 N)
    q_envelope = 6 * n_floor + 16
    p_floor = 2.0 * math.exp(-2.0) / (math.pi**2 * n_floor**4)
    ax1.plot(q_envelope, p_floor, color=RED, linewidth=2.1)
    ax1.set_yscale("log")
    ax1.set_xscale("log")
    ax1.set_xlabel("logical circuit qubits (large-N envelope ≈ 6n+16)")
    ax1.set_ylabel("certified universal factoring floor")
    ax1.set_title("Certified guarantee is far more conservative", loc="left")
    ax1.grid(which="both", color=LIGHT_GRAY, linewidth=0.7)

    for n_value in [10, 256, 2048]:
        q = 6 * n_value + 16
        p = 2.0 * math.exp(-2.0) / (math.pi**2 * n_value**4)
        shots = math.ceil(math.log(0.01) / math.log1p(-p))
        ax1.scatter([q], [p], color=RED, s=24, zorder=5)
        ax1.annotate(
            f"n={n_value}\n99%: {shots:.2g} shots",
            xy=(q, p),
            xytext=(8, 7 if n_value != 256 else -26),
            textcoords="offset points",
            fontsize=7.4,
            color=INK,
        )
    ax1.set_xlim(28, 16_000)
    ax1.yaxis.set_major_locator(LogLocator(base=10, numticks=7))

    fig.suptitle(
        "Figure 4 — logical qubits, success probability, and shots",
        fontsize=12,
        fontweight="bold",
        y=1.03,
    )
    save_figure(fig, "figure4_qubits_success")

    write_csv("figure4_success_by_input.csv", list(rows[0]), rows)
    write_csv("figure4_success_summary.csv", list(summary[0]), summary)


def forecast_rows() -> list[dict]:
    factors = [
        ("hardware scale by 2030", 0.05, 0.20, 0.40),
        ("logical survival for the full workload", 0.02, 0.10, 0.35),
        ("decoder finishes within 1 ms", 0.25, 0.55, 0.85),
        ("system / factory throughput", 0.40, 0.55, 0.82),
        ("verified end-to-end integration", 0.25, 0.60, 0.80),
        ("wall-clock beats best classical route", 0.50, 0.80, 0.90),
    ]
    rows = [
        {"factor": name, "low": low, "base": base, "high": high}
        for name, low, base, high in factors
    ]
    for scenario, idx in [("low_product", 1), ("base_product", 2), ("high_product", 3)]:
        value = math.prod(r[idx] for r in factors)
        rows.append({"factor": scenario, "low": value if idx == 1 else "", "base": value if idx == 2 else "", "high": value if idx == 3 else ""})
    return rows


def combined_preview() -> None:
    stems = [
        "figure1_formalization_gap_map",
        "figure2_system_response_mapping",
        "figure3_distance_time_qubits",
        "figure4_qubits_success",
    ]
    fig, axes = plt.subplots(2, 2, figsize=(14.0, 9.0))
    for ax, stem, label in zip(axes.flat, stems, ["Figure 1", "Figure 2", "Figure 3", "Figure 4"]):
        ax.imshow(plt.imread(HERE / f"{stem}.png"))
        ax.axis("off")
        ax.set_title(label, loc="left", fontsize=12, fontweight="bold", pad=4)
    fig.tight_layout(pad=1.0)
    fig.savefig(HERE / "all_four_figures_preview.png", dpi=180)
    plt.close(fig)


def main() -> None:
    set_style()
    figure1()
    sys_rows = system_rows()
    figure2(sys_rows)
    figure3(sys_rows)
    succ_rows = success_rows()
    succ_summary = aggregate_success(succ_rows)
    figure4(succ_rows, succ_summary)
    write_csv("forecast_2030_fermi.csv", ["factor", "low", "base", "high"], forecast_rows())
    manifest = {
        "git_head": git_head(),
        "generated_from_dirty_worktree": True,
        "figure_1_sources": [
            "GAPS_CAINXU_QCLA.md",
            "FormalRV/Audit/GidneyEkera2021/Semantic/Reports/GE2021_FAITHFULNESS_GAP_MAP.md",
            "FormalRV/Audit/Gidney2025/Semantic/Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md",
            "FormalRV/Audit/Gidney2025/Resource/ToffoliReproduction.lean",
        ],
        "figure_2_3_executable_sources": [
            "ftq_vm/backend/reaction.py",
            "ftq_vm/backend/factory_geometry.py",
            "ftq_vm/backend/system_params.py",
        ],
        "figure_4_sources": [
            "FormalRV/Framework/PaperClaims.lean",
            "SQIR Shor width formulas described in README.md",
            "PNAS 120(13):e2218775120 Figure 4C domain and certified bound",
        ],
        "important_scope_limit": "No logical-error-rate or QEC survival model is included.",
    }
    (HERE / "data_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    combined_preview()


if __name__ == "__main__":
    main()
