# Gidney2025: semantic review

**Current status (2026-10-01).** Every `spec` row of `Gidney2025.prog` on the path from the
top program to its leaves is proved at its lowered body from the parsed callee rows only, with
standard axioms. `Composition/TopRow4` proves the top row. `top_outcomes_of_gap` derives the
final `1/8` outcome from `Assumption2Gap`, which is the paper's Assumption 2, kept as an explicit
hypothesis. `Composition/TopNonvacuous` shows that the top hypotheses are satisfiable. The shared
whole-tree build of 2026-10-01 built every module of this lane. The record is
[GIDNEY2025_CLOSURE_2026-09-30](../../../../docs/maintenance/GIDNEY2025_CLOSURE_2026-09-30.md).
On 2026-10-01 `Compilation/PrintedSpec.artifact_meets_printed_spec` connected that row to the
artifact: `Gidney2025.qppm` meets its own printed program row on a noisy machine, with
admission proved by contracts and only `Assumption2Gap` beyond the row's own hypotheses.
The dated entries below are historical.

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

September 25: the current aggregate and fresh census pass, with
6684 accepted clean gates and 332 matching parsed-spec bindings.
The readout-admission lemma `mx_subtracted_family` is installed in the existing
reverse-step module. It handles the coherent representative; composition on the
actual marginal output is still open. Thirty-three reviewed bypassing/dependent
declarations were removed. Nineteen existing primitive specifications were
manually reviewed and revalidated; this is a lower bound, with zero new whole
specifications closed. Gidney2025's final 1/8 outcome and the exact global count remain open;
see the latest gap map for scope and evidence.

The reverse suffix now composes both products, both phase loops and
both releases through parsed assertions in `products_vents_releases_family`.
Both product-word release inputs are derived, and the data labels are restored.
`mx_table_family` reuses the existing graph-readout assertion and proves that the
retained address determines the measured word. Focused checks pass; actual incoming
state admission, complete reverse/parent proofs, aggregate validation and final
outcome remain open. See the latest gap-map entry before using older counts.

Release repair, 2026-09-24: the authored release pre/postconditions now preserve
all spectators outside the private measurement band. The first-loop call and both
fourth-loop calls use the generalized source consumer without inspecting callee
locality. Focused checks passed; current aggregate certification, the fresh census
and final outcome remain open. See the [gap map](Reports/CONTRACT_CHAIN_GAP_MAP.md).

Encapsulated phase repair, 2026-09-24: the reverse product calls and both
phase-correction loops now compose through parsed pre/postconditions in
`HoareUnloop3StepCells.products_vents_family`. The fourth-loop proof reuses the
same shared phase and loop facts. Archived-cache checks passed; current aggregate
validation, the fresh census and the final outcome remain open.

September 24: reviewed assertion-bypassing caller proofs and their dependent claims
were removed. The reverse product composition now consumes the parsed source
assertions. Current-source rebuilding and the fresh census remain pending; see the
[gap map](Reports/CONTRACT_CHAIN_GAP_MAP.md) before using older completion counts.

[Audit index](../../README.md) · [Program files](..) · [Resource proofs](../Resource/README.md)

Proofs are grouped by the program operation they justify: arithmetic, lookup, preparation, readout, loops and whole-program composition. `Bindings` connects proofs to parsed source; `Validation` contains regression and counterexample checks.

`Reports` preserves earlier gap maps and handoff notes. They are historical records, not current resource certificates. Existing theorem namespaces are retained for compatibility; use the file paths below when importing modules.

## Proof categories

| Folder | Lean files |
|---|---:|
| [Arithmetic/Adders](Arithmetic/Adders/README.md) | 21 |
| [Arithmetic/Contracts](Arithmetic/Contracts/README.md) | 1 |
| [Arithmetic/Modular](Arithmetic/Modular/README.md) | 46 |
| [Arithmetic/PhaseProducts](Arithmetic/PhaseProducts/README.md) | 26 |
| [Bindings](Bindings/README.md) | 3 |
| [Cleanup](Cleanup/README.md) | 14 |
| [Compilation](Compilation/README.md) | 7 |
| [Compilation/Admission](Compilation/README.md) | 9 |
| [Composition](Composition/README.md) | 9 |
| [Contracts](Contracts/README.md) | 5 |
| [Lookup](Lookup/README.md) | 13 |
| [Loops/Loop1/Coherent](Loops/Loop1/Coherent/README.md) | 5 |
| [Loops/Loop1/Composition](Loops/Loop1/Composition/README.md) | 15 |
| [Loops/Loop1/Locality](Loops/Loop1/Locality/README.md) | 1 |
| [Loops/Loop1/Readout](Loops/Loop1/Readout/README.md) | 2 |
| [Loops/Loop1/State](Loops/Loop1/State/README.md) | 1 |
| [Loops/Loop2/Composition](Loops/Loop2/Composition/README.md) | 10 |
| [Loops/Loop2/State](Loops/Loop2/State/README.md) | 3 |
| [Loops/Loop3/A2/Composition](Loops/Loop3/A2/Composition/README.md) | 14 |
| [Loops/Loop3/A2/Locality](Loops/Loop3/A2/Locality/README.md) | 9 |
| [Loops/Loop3/A2/Lowering](Loops/Loop3/A2/Lowering/README.md) | 23 |
| [Loops/Loop3/A2/State](Loops/Loop3/A2/State/README.md) | 12 |
| [Loops/Loop3/Coherent](Loops/Loop3/Coherent/README.md) | 17 |
| [Loops/Loop3/Composition](Loops/Loop3/Composition/README.md) | 40 |
| [Loops/Loop3/Locality](Loops/Loop3/Locality/README.md) | 15 |
| [Loops/Loop3/Readout](Loops/Loop3/Readout/README.md) | 2 |
| [Loops/Loop3/State](Loops/Loop3/State/README.md) | 19 |
| [Loops/Loop4/Composition](Loops/Loop4/Composition/README.md) | 47 |
| [Loops/Loop4/Locality](Loops/Loop4/Locality/README.md) | 7 |
| [Loops/Loop4/Readout](Loops/Loop4/Readout/README.md) | 8 |
| [Loops/Loop4/State](Loops/Loop4/State/README.md) | 4 |
| [Loops/Unloop2/Composition](Loops/Unloop2/Composition/README.md) | 6 |
| [Loops/Unloop2/State](Loops/Unloop2/State/README.md) | 2 |
| [Loops/Unloop3/Coherent](Loops/Unloop3/Coherent/README.md) | 55 |
| [Loops/Unloop3/Composition](Loops/Unloop3/Composition/README.md) | 10 |
| [Loops/Unloop3/Locality](Loops/Unloop3/Locality/README.md) | 1 |
| [Preparation](Preparation/README.md) | 7 |
| [Primes](Primes/README.md) | 24 |
| [Readout/Fourier](Readout/Fourier/README.md) | 7 |
| [Readout/Graph](Readout/Graph/README.md) | 20 |
| [Readout/Outcomes](Readout/Outcomes/README.md) | 17 |
| [Validation](Validation/README.md) | 3 |

## Reports

- [CONTRACT_CHAIN_GAP_MAP](Reports/CONTRACT_CHAIN_GAP_MAP.md)
- [CONTRACT_CHAIN_GAP_MAP_HISTORY_2026_09_09](Reports/CONTRACT_CHAIN_GAP_MAP_HISTORY_2026_09_09.md)
- [GIDNEY25_FAITHFULNESS_GAP_MAP](Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md)
- [LOOP1_PAPER_FAITHFUL_GAP](Reports/LOOP1_PAPER_FAITHFUL_GAP.md)
- [PreviousOverview](Reports/PreviousOverview.md)
- [REORG_PLAN](Reports/REORG_PLAN.md)
- [REUSED_MODEXP_AUTORESEARCH](Reports/REUSED_MODEXP_AUTORESEARCH.md)

## Tools

- [our_readout_shor_success.py](Tools/our_readout_shor_success.py)
