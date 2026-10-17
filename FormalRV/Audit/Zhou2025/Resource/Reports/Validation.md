# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: the RSA-2048 point of [arXiv:2505.15907v1](https://arxiv.org/abs/2505.15907) at Table II's
parameters. The audit is incomplete: logical program and counts only.

| Check | Result and scope |
|---|---|
| `main.exe progc FormalRV/Audit/Zhou2025/Zhou2025.prog --check` | 1 line-identical, 0 differ, 0 refused. The stored `.qppm` (2,098 lines joined, 85 member files) is the compilation of the source. |
| Stage folders | Converted with `scripts/program_sources.py split`; the joined text equals the single-file source and the single-file compile byte for byte. |
| `lake env lean FormalRV/Audit/Zhou2025/Semantic/Bindings/Source.lean` | Exit 0; 5 `#verify_clean` gates accept with the standard axioms only. |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/ToffoliCount.lean` | Exit 0; 10 gates accept (standard axioms only), including `zhRecycled_elab_cost` (every parameter point) and `zhou_toffoli_at_table_two` (6,902,206,416). |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/PaperModel.lean` | Exit 0; 9 gates accept. |
| `lake build FormalRV.Targets.Zhou2025` | Exit 0, 4,246 jobs, no errors; all 24 `#verify_clean` gates of the Zhou modules accept with the standard axioms only. |
| `dune exec analysis/system_sensitivity/zhou_cases.bc` (from `compiler/`) | `zhou_cases: all checks pass` (the GE2021 transcription cross-check, the Table II counts, the estimator and printed counts, the budget, the runtime, the movement and both forms of Eq. (6)). |
| `export_zhou.exe ../FormalRV/Audit/Zhou2025/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json`. |
| Encoded stage, system listing, resource VM | Not produced. The paper's transversal gates and movement have no FormalRV operation; a lattice-surgery `.qec` would be a different architecture and is not generated under this paper's name. |

Source counts at Table II (`n_e = 3029`): 1,010 exponent windows, 544 multiplication windows per
pass, 1,098,880 lookup-additions, 6,258 Toffolis per lookup-addition, 3,696 per fold pair,
6,884,256,960 in the multiplications and 17,949,456 in the two runway preparations.

Gidney–Ekerå baseline at a 900 µs cycle (finding Z6), from the repository's copy of their
estimator, run from `FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/papermodel` as
`ge.eh_rsa(2048, 1e-3, reaction_time=tr, cycle_time=900e-6)` with `import estimate_costs_param as ge`:

```text
reaction 9 ms: 19.2 Mq, 189.2 d/attempt, 274.2 d with retries, total_error 0.31
reaction 1 ms: 50.9 Mq, 70.1 d/attempt, 103.0 d with retries, total_error 0.32
```

Cross-check of the transcription: the same Toffoli `define`s at GE2021's own point give
2,714,641,288, which is exactly the `|AutoCCZ>` count of GE2021's stored VM verdict
(`FormalRV/Audit/GidneyEkera2021/Resource/Reports/PaperPoint/vm.json`).

## Lean target build

```text
LEAN_NUM_THREADS=3 lake build FormalRV.Targets.Zhou2025
...
✔ [4246/4246] Built FormalRV.Targets.Zhou2025 (1.8s)
Build completed successfully (4246 jobs).
```

The build also recompiled the dependents of `FormalRV/Arithmetic/Windowed/WindowedCostModel.lean`,
which gained parametric forms of Gidney–Ekerå's accounting (definitions added; the existing ones are
unchanged and proved to be their instance).
