# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: the RSA-2048 point of [arXiv:2505.15907v1](https://arxiv.org/abs/2505.15907) at Table II's
parameters. The audit is incomplete: logical program and counts, an encoded stage with transversal
logical gates, and a system listing at Table II's point with the resource VM's verdict
([below](#system-listing-and-vm-verdict)); the paper's decoding, error model and factory internals
are not checked.

| Check | Result and scope |
|---|---|
| `main.exe progc FormalRV/Audit/Zhou2025/Zhou2025.prog --check` | 1 line-identical, 0 differ, 0 refused. The stored `.qppm` (2,112 lines joined, 85 member files) is the compilation of the source. The Lean pin `Compilation.gadgets_are_the_compilation` / `program_is_the_compilation` checks the same equation with the verified pass chain (`compileKW false .off`) in the kernel. |
| Stage folders | Converted with `scripts/program_sources.py split`; the joined text equals the single-file source and the single-file compile byte for byte. |
| `lake env lean FormalRV/Audit/Zhou2025/Semantic/Bindings/Source.lean` | Exit 0; 6 `#verify_clean` gates accept with the standard axioms only. |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/ToffoliCount.lean` | Exit 0; 10 gates accept (standard axioms only), including `zhRecycled_elab_cost` (every parameter point) and `zhou_toffoli_at_table_two` (6,902,206,416). |
| `lake build FormalRV.Targets.Zhou2025` | Exit 0, 4,866 jobs (2026-10-20, after the readout lowering and the readout event moved to shared modules); the source row of `Semantic/Driver` (`zh_top_semantic`, `source_contract`: the recycled-window driver meets `zhou2025`) and the success-probability chain of `Semantic/Compilation` (pins, admission, end-to-end, printed row, stochastic form and the Table II arithmetic) accept with the standard axioms only; no theorem assumes the source contract. 92 `#verify_clean` gates in the Zhou modules (22 in `Semantic/Driver`), 50 in the shared `Semantic/Shared/Readout/Semiclassical` (its `Recycled` part holds the recycled-window argument and the readout's lowering since 2026-10-20) and 4 in the shared `Semantic/Shared/Readout/Outcomes/ReadBaseEvent` (the readout event, moved from `Compilation/PrintedSpec`) ([Semantic/Driver](../../Semantic/Driver/README.md), [Semantic/Compilation](../../Semantic/Compilation/README.md)). On 2026-10-21, with `Semantic/Compilation/SpecText` (5 gates: the artifact's 42 spec blocks are the source's, transported by P8, kernel and text checks) and `Semantic/Compilation/GadgetRows` (7 gates: every gadget row meets its printed located row given its source row), the target builds with 4,941 jobs and `scripts/check_duplication.py` passes. |
| `qec_sys_staged` on counterfactual machines (2026-10-21) | The recipe below on the stored `.qec`, with the machine of [Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md) (factory and request latency 1 µs): contract 237,508,751,446,250,120 ns (2,748.9 d), 191 s, 3.5 GB; with [Counterfactual_ready_magic_fast_route](../Inputs/Counterfactual_ready_magic_fast_route/README.md) (and routes of 1 µs): 147,129,162,174,493,520 ns (1,702.9 d). Compiler contracts, not VM verdicts; the per-gadget figures are in [RUNTIME_ATTRIBUTION](RUNTIME_ATTRIBUTION.md). |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/PaperModel.lean` | Exit 0; 9 gates accept. |
| `dune exec analysis/system_sensitivity/zhou_cases.bc` (from `compiler/`) | `zhou_cases: all checks pass` (the GE2021 transcription cross-check, the Table II counts, the estimator and printed counts, the budget, the runtime, the movement and both forms of Eq. (6)). |
| `export_zhou.exe ../FormalRV/Audit/Zhou2025/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json`. |
| `prepare_qec` (below) | The encoded stage [Zhou2025.qec](../../Zhou2025.qec/sources), 308,055 bytes, md5 `cd87e5abe1a7a0fcc1298f35599c8662`; the committed compiler reproduces it byte for byte (2026-10-19). |
| `qec_sys_staged` (below) | The listing [Zhou2025.sysprog](../../Zhou2025.sysprog/sources), 7,309,076 bytes (36,461 lines), md5 `278f0c445475c09a861c0552d8f69063`, reproduced byte for byte; program contract 21,357,048 qubits and 325,716,867,977,191,120 ns. |
| `resource_vm Zhou2025.sysprog --json --require-specs --machine Resource/Inputs/paper.machine --inputs Resource/Inputs/paper.inputs` | **`RESOURCE_VALIDATED`**, peak 18,214,128 qubits, runtime 325,716,867,977,191,120 ns (3,770 days), 392,936 summary nodes, 1,713 cpu seconds, 11.9 GB (VM source `0919f047`). |
| `point_folder verify FormalRV/Audit/Zhou2025/Resource/Reports/PaperPoint --root . --paper` | PASS (2026-10-19): installed by `point_folder install-paper` with the stage folder; the stored files are consistent and the verdict comes from the tree's VM sources. |

## System listing and VM verdict

```text
prepare_qec FormalRV/Audit/Zhou2025/Zhou2025.qppm --code surface --distance 27 --requires
  --opt synth-rotations --opt grid-layers --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh
  --opt reset-read --opt fuse-cx-pair --opt fuse-cx --opt fuse-cz --opt transversal-gates
  --opt fuse-fanout --opt dead-port-read -o Zhou2025.qec
qec_sys_staged Zhou2025.qec --machine Resource/Inputs/paper.machine --maintenance background
  --point Resource/Inputs/paper.inputs --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,
  parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,
  layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,
  min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,distance-loops,
  call-ranges,exact-quotients,table-slots,scaled-presences -o Zhou2025.sysprog
```

The encoded stage uses transversal logical gates (`docs/design/TRANSVERSAL_GATES.md`): 39
transversal CX, 10 CZ and 6 XCX statements (CX with the control conjugated by the rotated surface
code's H̄). Five merges remain lattice surgery: the fan-outs of `cPrepMasked` and of
`unaryQROMSegCoh` (a Z⊗Z merge and a multi-target X merge each; the paper's GHZ copies are not
implemented) and one Y⊗Z item in `synthItemZ21`. The listing's options are Jacinto2026's (GE2021's
25, `exact-quotients` and `table-slots`) and `scaled-presences`, which cuts the window loop at its
partial last window (`docs/design/QEC_TO_SYS_PASSES.md`).

The VM admits the listing at Table II's point: peak **18,214,128** qubits (the paper: 19 M atoms) and
runtime **325,716,867,977,191,120 ns**, 3,770 days (the paper: 5.6 days; finding Z8). Per Toffoli of
the source count, 6,902,206,416, that is 47 ms; the machine's CCZ factory latency, an assumption
([Inputs](../Inputs/README.md)), is 34 ms. The verdict needed the step-loop rules X7-X15 and
Symsum's prefix-sum tables (Proto F7) of `docs/design/DECLARED_TRIP_CLOCKS.md`: each window's
readout runs `min(x, 31)` rotations, `x = (3m + i) % 2026`, whose lengths are rotation-synthesis
words at table-valued indices, and the window loop is now cut only where that changes form
(windows 0-10 and 676-686 apart; 11-675 and 687-1008 each walked once per parity of `m`).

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
