# Validation receipts, 2026-10-17 (stages of 2026-10-21)

[Resource findings](../README.md) · [Guide](../../README.md)

Target: the RSA-2048 point of [arXiv:2505.15907v1](https://arxiv.org/abs/2505.15907) at Table II's
parameters. The audit is incomplete: logical program and counts, an encoded stage with transversal
logical gates, and a system listing at Table II's point with the resource VM's verdict
([below](#system-listing-and-vm-verdict)); the paper's decoding, error model and factory internals
are not checked.

| Check | Result and scope |
|---|---|
| `prepare_mapped_qppm.exe FormalRV/Audit/Zhou2025/Zhou2025.prog --accx-open -o OUT.qppm` (2026-10-21) | 0 mapped calls inlined, so progc's compilation; each Toffoli through one `|AutoCCZ>` (S-ACCX and S-ACCX-OPEN, GE2021's form; the paper's MAJ and UMA take a distilled CCZ state whose measurements decide the CZ fix-ups, `main.tex:555-559`). The stored `.qppm` (155,098 bytes joined, 85 member files, md5 `32af8d72fde4c5a8fe005e7503e4bc9e`) is the output byte for byte, and two runs agree. The Lean pin `Compilation.gadgets_are_the_compilation` / `program_is_the_compilation` checks the same equation with the verified pass chain (`compileKW false .autoOpen`) in the kernel. Before 2026-10-21 the stage was `progc`'s default for this unit (`Progc.uses_tof` has no entry for Zhou2025), each Toffoli the dictionary's seven-T body (29 `|T>` preparation statements, now 1); `main.exe progc … --check` now reports the unit as differing for that reason. |
| Stage folders | Converted with `scripts/program_sources.py split`; the joined text equals the single-file source and the single-file compile byte for byte. |
| `lake env lean FormalRV/Audit/Zhou2025/Semantic/Bindings/Source.lean` | Exit 0; 6 `#verify_clean` gates accept with the standard axioms only. |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/ToffoliCount.lean` | Exit 0; 10 gates accept (standard axioms only), including `zhRecycled_elab_cost` (every parameter point) and `zhou_toffoli_at_table_two` (6,902,206,416). |
| `lake build FormalRV.Targets.Zhou2025` | Exit 0, 4,866 jobs (2026-10-20, after the readout lowering and the readout event moved to shared modules); the source row of `Semantic/Composition` (`zh_top_semantic`, `source_contract`: the recycled-window driver meets `zhou2025`) and the success-probability chain of `Semantic/Compilation` (pins, admission, end-to-end, printed row, stochastic form and the Table II arithmetic) accept with the standard axioms only; no theorem assumes the source contract. 92 `#verify_clean` gates in the Zhou modules (22 in `Semantic/Composition`), 50 in the shared `Semantic/Shared/Readout/Semiclassical` (its `Recycled` part holds the recycled-window argument and the readout's lowering since 2026-10-20) and 4 in the shared `Semantic/Shared/Readout/Outcomes/ReadBaseEvent` (the readout event, moved from `Compilation/PrintedSpec`) ([Semantic/Composition](../../Semantic/Composition/README.md), [Semantic/Compilation](../../Semantic/Compilation/README.md)). On 2026-10-21, with `Semantic/Compilation/SpecText` (5 gates: the artifact's 42 spec blocks are the source's, transported by P8, kernel and text checks) and `Semantic/Compilation/GadgetRows` (7 gates: every gadget row meets its printed located row given its source row), the target builds with 4,941 jobs and `scripts/check_duplication.py` passes. |
| `qec_sys_staged` on counterfactual machines (2026-10-21) | The recipe below on the stored `.qec`, with the machine of [Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md) (factory and request latency 1 µs): contract 289,921,072,191,227,400 ns (3,355.6 d), 209 s, 3.3 GB; with [Counterfactual_ready_magic_fast_route](../Inputs/Counterfactual_ready_magic_fast_route/README.md) (and routes of 1 µs): 178,712,202,053,915,600 ns (2,068.4 d). Compiler contracts, not VM verdicts; the per-gadget figures are in [RUNTIME_ATTRIBUTION](RUNTIME_ATTRIBUTION.md). |
| `lake env lean FormalRV/Audit/Zhou2025/Resource/Logical/PaperModel.lean` | Exit 0; 9 gates accept. |
| `dune exec analysis/system_sensitivity/zhou_cases.bc` (from `compiler/`) | `zhou_cases: all checks pass` (the GE2021 transcription cross-check, the Table II counts, the estimator and printed counts, the budget, the runtime, the movement and both forms of Eq. (6)). |
| `export_zhou.exe ../FormalRV/Audit/Zhou2025/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json`. |
| `prepare_qec` (below) | The encoded stage [Zhou2025.qec](../../Zhou2025.qec/sources), 329,225 bytes, md5 `8ab177b8b0545e45c797ad6b4179650a` (2026-10-21, from the `|AutoCCZ>` stage; 308,055 bytes, md5 `cd87e5ab`, before). |
| `qec_sys_staged` (below) | The listing [Zhou2025.sysprog](../../Zhou2025.sysprog/sources), 6,489,188 bytes, md5 `bb4ad9565a2d3473591cad760a4ac602`, 160 s, 3.6 GB; program contract 19,959,960 qubits and 378,129,354,174,176,400 ns. |
| `resource_vm Zhou2025.sysprog --json --require-specs --machine Resource/Inputs/paper.machine --inputs Resource/Inputs/paper.inputs` | **`RESOURCE_VALIDATED`**, peak 18,115,704 qubits, runtime 378,129,354,174,176,400 ns (4,376 days), 251,078 summary nodes, 4,031 cpu seconds, 12.6 GB (VM source `0919f047`, 2026-10-21). |
| `point_folder verify FormalRV/Audit/Zhou2025/Resource/Reports/PaperPoint --root . --paper` | PASS (2026-10-21): installed by `point_folder install-paper --replace` with the stage folder; the stored files are consistent and the verdict comes from the tree's VM sources. |
| `export_hierarchy --hrs both` / `--hrs pin` on `Resource/Runtime/Zhou2025.prog.runtime` (2026-10-21) | `ESTABLISHED`: the full program's longest path at the paper's 1 ms Toffoli, 470,445,788,000,000 ns (5.445 d), all 6,902,206,416 source Toffolis scheduled, 1,113 unit certificates checked, 530 s, 3.0 GB ([Runtime](../Runtime/README.md)). The `.qppm` row (with `walk marks`): `ESTABLISHED`, 580,605,470,433,000,000 ns (6,720 d), 1,127,947 memo hits and 214 certificates, 3,461 s, 12.0 GB; without `marks` the walk reused no unit (8,832 units, 25 GB heap, stopped). The `.qec` row: `ESTABLISHED`, 33,542,332,885,000,000 ns (388.2 d), 10,772,176 unit applications (all but 151 reused), 5,001 s, 6.0 GB, after a fix to the QEC planner (a `ppmrot`'s axis, T count and rounds are keyed). The System row is the listing's deadline ([`Zhou2025.system.json`](HierarchicalRuntime/Zhou2025.system.json)). |

## System listing and VM verdict

**2 November 2026: the stored verdict is stale and is not refreshed.**
- **The rerun:** the VM of record of the feature closure (`resource_vm.ml` `4323ff7e`) refuses this listing: `ERROR QUBIT_BUSY` at line 28695, the readout step loop of `zhRecycled`, after 1,739 CPU-s ([issue #28](https://github.com/yezhuoyang/FormalRV/issues/28)).
- **A false refusal:** the multiplication before the loop releases the exponent patches 188.4 s before the loop starts. The VM of record lays the loop's windows from 222.1 s before its start, because of round-3's widening of a use's window by its frame's base slack. `main`'s VM (`9f5f11ea`) lays them from the loop's start. A 15-line reproducer is in the issue. The VM change is the owner's decision.
- **On the fixed VM (3 November 2026):** VM `070b95d3` (the #28 fix, 7912a1f15), strict, the point tool's rerun command. It ran past the point where the VM of record refused, then was stopped at the lane's 18 GB footprint cap (18,432 MB after 2,755 s, about 2,750 CPU-s), with no verdict and no refusal.
- **Stands until resolved:** the verdict below, from VM `0919f047`, which needed 4,030 CPU-s. It needs a run on a machine with more than 18 GB to refresh.
- **Where it is tracked:** [`docs/maintenance/CLOSURE_SPLIT_2026-11-02.md`](../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md), lane mac.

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

The encoded stage uses transversal logical gates (`docs/design/TRANSVERSAL_GATES.md`): 23
transversal CX, 6 CZ and 2 XCX statements (CX with the control conjugated by the rotated surface
code's H̄). Seventeen merges remain lattice surgery: the fan-outs of `cPrepMasked` and of
`unaryQROMSegCoh` (a Z⊗Z merge and a multi-target X merge each; the paper's GHZ copies are not
implemented), one Y⊗Z item in `synthItemZ21`, and the three couplings of each `|AutoCCZ>` (in
`cuccaroMAJ`, `cuccaroUMA`, `powerProduct` and `unaryQROMSegCoh`), which R1 lowers by surgery: its
transversal coupling (`Rules1.transversal_ccz`) covers a plain CCZ state only. Before 2026-10-21 the
seven-T bodies were re-fused by `fuse-toffoli` into plain CCZ states consumed transversally (39 CX,
10 CZ, 6 XCX, five merges). The listing's options are Jacinto2026's (GE2021's
25, `exact-quotients` and `table-slots`) and `scaled-presences`, which cuts the window loop at its
partial last window (`docs/design/QEC_TO_SYS_PASSES.md`).

The VM admits the listing at Table II's point: peak **18,115,704** qubits (the paper: 19 M atoms) and
runtime **378,129,354,174,176,400 ns**, 4,376 days (the paper: 5.6 days; finding Z8). Per Toffoli of
the source count, 6,902,206,416, that is 55 ms; the machine's `|AutoCCZ>` factory latency, an
assumption ([Inputs](../Inputs/README.md)), is 34 ms, and the state's surgery couplings take the
rest of a Toffoli's 117 ms. The verdict needed the step-loop rules X7-X15 and
Symsum's prefix-sum tables (Proto F7) of `docs/design/DECLARED_TRIP_CLOCKS.md`: each window's
readout runs `min(x, 31)` rotations, `x = (3m + i) % 2026`, whose lengths are rotation-synthesis
words at table-valued indices, and the window loop is now cut only where that changes form
(windows 0-10 and 676-686 apart; 11-675 and 687-1008 each walked once per parity of `m`).

Source counts at Table II (`n_e = 3029`): 1,010 exponent windows, 544 multiplication windows per
pass, 1,098,880 lookup-additions, 6,258 Toffolis per lookup-addition, 3,696 per fold pair,
6,884,256,960 in the multiplications and 17,949,456 in the two runway preparations.

Gidney–Ekerå baseline at a 900 µs cycle (finding Z6), from the repository's copy of their
estimator (`FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/papermodel`, no longer in the tree; `git show 565dc7fad:<path>` recovers it), run as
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
