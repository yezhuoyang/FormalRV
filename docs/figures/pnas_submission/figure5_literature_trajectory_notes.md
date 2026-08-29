# Figure 5: literature trajectories and 2030 extrapolation

This figure replaces elicited annual probability curves with published system measurements and resource estimates. Every plotted marker maps to one row of `figure5_literature_trajectory_points.csv` and therefore to a concrete primary paper, source URL, metric definition, conversion, and bound type.

## What is fitted

- Neutral atoms: array/processor scale milestones from 2016-2025. The 448-atom fault-tolerant demonstration is context because it is not an array-capacity record.
- Decoder latency: integrated decode-and-control measurements. The 11.5 ns Helios core-only result is context.
- Decoder service: the repeatedly demonstrated scalable floor of at least 1 MHz. The 86.96 MHz Helios standalone result and reciprocal closed-loop latencies are context.
- Cultivation acceptance: paper-reported postselection acceptance. These points are especially heterogeneous in target output error, code distance, and noise model. The 99.24% multiplexed early-stage value omits escape and is context.
- CCZ supply: per-factory surface-code designs normalized to a 1 us code cycle. The Cain-Xu neutral-atom value is architecture-specific context.
- RSA-2048 qubits: the historical surface-code resource-estimate series reproduced by the source code accompanying Gidney 2025. Cain-Xu neutral-atom estimates are context because their published runtimes are 97-43000 days rather than one week.
- Syndrome bandwidth: raw syndrome bits generated per second are derived from the reported stabilizer/measure-qubit count and QEC-cycle duration for each demonstrated code block. Krinner 2022, Google 2023, and Acharya 2025 form the comparable surface-code-block fit; the smaller Caune 2026 stability patch is context. AFS 2022 and Camps 2024 are open triangles because they estimate aggregate large-scale transport demand (220 and up to 500 Gb/s), rather than per-block experimental throughput.

## Fit definition

For each positive-valued panel, ordinary least squares is applied to `log(value)` versus publication year. Cultivation acceptance uses `logit(value / 100)`. The pale band is plus or minus one residual standard deviation in transformed space. It is deliberately described as cross-paper scatter, not a confidence or prediction interval. The latency trend is floored at 0.05 us and the RSA trend at 1000 physical qubits to avoid physically meaningless unconstrained extrapolation.

The generated 2030 values are in `figure5_literature_extrapolation_summary.csv`. The syndrome-load fit reaches about 0.14 Gb/s per surface-code block in 2030, but this is a workload extrapolation rather than demonstrated link capacity. Run:

```text
python docs/figures/pnas_submission/build_figure5_literature_trajectory.py
```

before compiling the LaTeX figure after changing any source-data row.

## Interpretation for the forecast

This plot does not itself assign a probability to success in 2030. It shows which auditable assumptions have a literature trend that reaches the FormalRV threshold and which do not. A probability model should be added only after choosing uncertainty distributions for the extrapolated parameters and accounting for dependence between them.
