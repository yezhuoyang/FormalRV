# Four-figure PNAS design package

This directory contains a meeting-ready first design of the four requested figures. Each figure is
available as an editable vector SVG and a 300 dpi PNG. The CSV files are the plotted data, and
[`generate_figures.py`](generate_figures.py) regenerates every artifact from the current repository.

The central visual convention is deliberate:

- **paper claim** means a value reported by Cain–Xu 2026, Gidney–Ekerå 2021, or Gidney 2025;
- **checked** means reproduced from an executable source, counted on a circuit object, or proved in
  Lean;
- **scenario** means an explicit mapping introduced for sensitivity analysis, not a new empirical
  measurement;
- no logical-error rate is invented. Wherever it is needed, the figure says so.

## Figure 1 — Formalization gap map

![Figure 1](figure1_formalization_gap_map.png)

**Proposed caption.** Panel A reports quantitative ratios between each FormalRV value and the
corresponding paper value. Cain–Xu's measured runtime is 6.00× the 97-day headline, its measured
Toffoli count is 5.05× the inherited count, and even the maximum-charity runtime is 1.64× the
headline. The full FormalRV vanilla layout is 1.30× the reproduced GE2021 paper board. Gidney 2025's
mixed-adder count is 1.043× the paper's Toffoli count, while its arithmetic-only footprint uses
89.8% of the stated one-million-qubit cap. Panel B counts confirmed/unconditional, named/conditional,
and open/gap items in each paper-specific audit.

**Meeting line.** “The contribution is not merely another estimate: every arrow tells the reader
which claim has an executable witness and which bridge is still an assumption.”

Primary local sources: `GAPS_CAINXU_QCLA.md`,
`FormalRV/Audit/GidneyEkera2021/Semantic/Reports/GE2021_FAITHFULNESS_GAP_MAP.md`,
`FormalRV/Audit/Gidney2025/Semantic/Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md`, and
`FormalRV/Audit/Gidney2025/Resource/ToffoliReproduction.lean`.

## Figure 2 — System response mapping

![Figure 2](figure2_system_response_mapping.png)

**Proposed caption.** Panel A plots the three components and their maximum across distance. The
system response floor is

\[
t_{\mathrm{sys}}(d,F)=\max\!\left[
d\,t_{\mathrm{cycle}},\;
t_{\mathrm{trigger}}+t_{\mathrm{transit}}+
\frac{V(d)}{B}+\frac{V(d)}{D}+t_{\mathrm{decide}},\;
\left\lceil\frac{t_{\mathrm{CCZ}}(d)}{F}\right\rceil t_{\mathrm{cycle}}
\right],
\]

where \(V(d)=2d(d^2-1)\) syndrome checks for the declared two-patch merge. Panel B shows the full
distance-by-factory-count response surface at 100 Gbit/s and 10 billion checks/s. Panel C shows the
readout-bandwidth-by-decoder-service surface at \(d=27,F=28\). White points mark the reference
parameters. At that point the logical hold is 27 µs, the classical loop 4.724 µs, and magic delivery
5 µs, giving a 27-µs floor. A one-factory design instead delivers at 135 µs.

**Meeting line.** “A logical clock is not one constant. It is whichever of code hold, classical
reaction, or magic delivery is slowest at that design point.”

Executable sources: `ftq_vm/backend/reaction.py`, `ftq_vm/backend/factory_geometry.py`, and
`ftq_vm/backend/system_params.py`.

## Figure 3 — Distance to time and qubits

![Figure 3](figure3_distance_time_qubits.png)

**Proposed caption.** Conditional distance sweep using the executable response and CCZ-factory
geometry models. Panel A re-times the live GE2021 cost script's 5.05-hour, \(d=27\) workload by the ratio
\(t_{\mathrm{sys}}(d)/t_{\mathrm{sys}}(27)\). The fixed-classical-plant and area-scaled-classical
curves separate when syndrome production outgrows a fixed decoder/link allocation. This is a
sensitivity mapping, not a newly scheduled trace. Panel B applies
\(2(d+1)^2\) physical qubits per surface-code tile to the same 28-factory geometry. The GE2021
workload reproduces 19.249 million qubits at \(d=27\); the full FormalRV vanilla register/routing
layout gives 25.071 million. Distance is a scenario input because a logical-error/survival model has
not yet selected the distance.

**Meeting line.** “Distance does two jobs at once: it changes the physical footprint and exposes the
system to a different control bottleneck. Picking it without a reliability and response model is
not an optimization.”

## Figure 4 — Qubits to algorithmic success and shots

![Figure 4](figure4_qubits_success.png)

**Proposed caption.** Algorithmic success before logical faults. Panel A evaluates every valid odd,
composite, non-prime-power input from 4 to 10 bits, matching the input domain of PNAS Figure 4C.
The logical-circuit width is
\(\lfloor\log_2(2N^2)\rfloor+4\lfloor\log_2(2N)\rfloor+11\). For each uniformly selected
\(1\le a<N\), a nontrivial gcd succeeds immediately; otherwise the plotted computable lower bound
uses \((4/\pi^2)\varphi(r)/r\) when order \(r\) gives a nontrivial square root of one. Points show
every valid input and the band shows the min–max range by input size. Panel B shows the certified
universal factoring floor \(2e^{-2}/(\pi^2\lfloor\log_2 N\rfloor^4)\), translated into repetitions
for 99% confidence. End-to-end success is
\(p_{\mathrm{algorithm}}p_{\mathrm{QEC}}(d)\); the unmodeled QEC factor is intentionally not plotted.

This panel is inspired by, but is not claimed to numerically reproduce, Figure 4C of the
[formally certified Shor implementation paper](https://obj.umiacs.umd.edu/pnas-quantum/pnas.2218775120.pdf).
It replaces empirical simulation with a documented per-instance lower-bound evaluation.

**Meeting line.** “We can already plot and certify the algorithmic part. The empty QEC multiplier is
the correct scientific statement today—not a guessed survival curve.”

## Reproduction and files

From the repository root:

```powershell
python docs/figures/pnas_submission/generate_figures.py
```

Key outputs:

- `all_four_figures_preview.png` — a single slide/contact sheet;
- `figure1_gap_map.csv` — transcribed claims, checked values, and residual gaps;
- `figure1_quantitative_gaps.csv` — all ratios in Figure 1A;
- `figure2_3_distance_sweep.csv` — all response, factory, time-sensitivity, and footprint values;
- `figure2_distance_factory_sweep.csv` — Figure 2B response surface;
- `figure2_bandwidth_decoder_sweep.csv` — Figure 2C response surface;
- `figure4_success_by_input.csv` — one row per valid input;
- `figure4_success_summary.csv` — min/median/mean/max by input size;
- `forecast_2030_fermi.csv` — editable probability factors for the forecast worksheet;
- `data_manifest.json` — source paths and git commit used for this render.

## 3D LaTeX forecast figure

[`figure5_fermi_forecast_3d_plot.tex`](figure5_fermi_forecast_3d_plot.tex) is an `\input`-ready
PGFPlots figure for the manuscript. Its quarterly source values are in
[`figure5_fermi_forecast_data.csv`](figure5_fermi_forecast_data.csv); the standalone compilation
wrapper is [`figure5_fermi_forecast_3d.tex`](figure5_fermi_forecast_3d.tex), and the rendered vector
output is [`figure5_fermi_forecast_3d.pdf`](figure5_fermi_forecast_3d.pdf).

The paper preamble needs `\usepackage{pgfplots}` and `\pgfplotsset{compat=1.18}`. If the main paper
is compiled from a different directory, set the CSV path before input:

```tex
\def\FermiForecastData{docs/figures/pnas_submission/figure5_fermi_forecast_data.csv}
\input{docs/figures/pnas_submission/figure5_fermi_forecast_3d_plot.tex}
```

**Proposed caption.** Fermi forecast for a quantum computer running Shor's algorithm to beat the
best classical wall clock by 2030. The X axis is calendar year, the logarithmic Y axis is conditional
probability, and the Z axis separates six necessary assumptions. Each assumption follows an
explicit monotone elicited-prior curve; the emphasized overall curve is their product. The base
2030 priors are 20% hardware capacity, 10% full-workload logical survival, 55% decoding within 1 ms,
55% system/factory throughput, 60% verified integration, and 80% quantum-over-classical wall-clock
advantage, yielding 0.290%. The curves express a transparent Fermi prior, not empirical frequencies,
and the product does not model correlations among assumptions.

The manifest records that the figures were generated from a dirty worktree because compilation work
was concurrently in progress. Before submission, regenerate from the final green commit and remove
that qualifier.
