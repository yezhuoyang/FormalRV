# GE2021: three additional source-bound Hoare contracts

Integration completed: the source-fresh aggregate passed (3829 jobs, 102 clean gates), and the GE coset/import migration plus all three outcome consumers passed their normal compatibility build (3876 jobs). See [HoareExpansion.md](HoareExpansion.md) for final scope and [HoareExpansionValidation.json](HoareExpansionValidation.json) for evidence. The lane-local validation notes below describe the earlier direct checks.


Follow-up pass, 2026-09-05. Scope: the exact requested `GE2021.draft_critiqr.prog`, beyond the earlier IQFTRead certificate. No `.prog`, compiler, resource formula, or quantum semantics was changed in this pass.

## Results and trust scope

[HoareLeaves.lean:41](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Composition/HoareLeaves.lean:41) binds the draft's `holdCtrl`, `copyWindowTo`, and `hadamards` specs. The checked draft gadget and definition bindings are reused from `HoareIQFTRead`, rather than reconstructed or independently parsed into another environment. `draft_leaf_specs` pins equality with the existing canonical semantic rows. Each final endpoint includes actual `Circ.call` elaboration and lowering to the same `BaseCom` whose contract is proved.

| Actual gadget | Final endpoint | Scope |
|---|---|---|
| `holdCtrl` | `holdCtrl_call_contract` | Universal `Hoare.Block`: any state satisfying the parsed local zero-control assertion is sent to the parsed one-control assertion. Other wires may carry arbitrary state. |
| `copyWindowTo` | `copyWindowTo_call_contract` | Universal, binder-aware `Hoare.Block`: each complete input label allowed by the parsed binder is mapped to the actual parsed `copyWindow(...)` assertion. The whole register is named by this spec. |
| `hadamards` | `hadamards_call_contract` | Explicit `Hoare.PreparedAt`: the parsed prepared zero input is sent to the parsed normalized sum. This endpoint is not advertised as a universal local assertion contract. |

Theorems retain explicit parameter lookups and physical bounds. The copying theorem additionally requires positive window width and the original source/target disjointness premise. These are arithmetic and layout hypotheses, not an assumed final-state conclusion. No theorem here claims resource correctness, coherent unlookup, the modular action of the full algorithm, or the final `1/8` event.

## The proofs now consume the shared composition rules

**Copying:** [Semantic/CopyWindow.lean:496](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Preparation/CopyWindow.lean:496) adds `copyWindowTo_basis_hoare`. Its invariant is the complete pure basis state after the first `m` actual CX actions. `Triple.range` composes existing `c_eval_cx_pure` actions. The final state is identified with the existing `copyWindowN` model by the existing `copyWindow_fold_eq` theorem. The old `copyWindowTo_correct` theorem now consumes this composed certificate, replacing its former `c_eval_loop_basis` proof block; its statement is unchanged.

[HoareLeaves.lean:101](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Composition/HoareLeaves.lean:101) then lifts that migrated prepared row using the shared `block_of_basis_specTriple` adapter. The lift actually proves pair action, well-typedness, locality, writer consistency, pre/post bounds, and post-wire coverage. Its CX tree is identified with the existing lowered fold by `gateCom_cxLevel_eq_foldl`. Thus arbitrary-state validity is derived from explicit missing premises, rather than inferred from the prepared row alone.

**Hadamards:** [HoareLeaves.lean:85](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Composition/HoareLeaves.lean:85) proves `hadamards_vector_loop` with invariant `density (bandMat dim base m * v)` for an arbitrary complex input vector `v`. Each H advances that invariant by the existing band-matrix recurrence. The prepared parsed endpoint consumes this loop certificate, the existing `bandMat_on_zeros_norm` theorem, and the existing `toVec_uniform_band` decoder. It does not introduce another Fourier/Hadamard semantics or another normalization proof. The wider vector theorem preserves amplitudes, but the parsed contract's prepared restriction remains visible.

**Control preparation:** [HoareLeaves.lean:53](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Composition/HoareLeaves.lean:53) uses the existing X pair action and `CellStep.ofMeet`, then the shared parsed writer adapter. Its universal claim is supported by the actual one-wire predicate calculation.

## Deleted and relocated code

1. Removed `geHad_spec_is_about_the_parsed_body` from `Semantic/SmallRows.lean`. Repository-wide Lean search found no callers. It bundled an existing body lowering and prepared theorem, and is superseded by the actual-call `hadamards_call_contract`. The useful `geHad_body` shape pin, original semantic row, lowerings, and satisfiability theorem remain.
2. Moved `hadamards_lower`, unchanged in statement, docstring, and proof, from `Semantic/CosetPrep.lean` to [Semantic/SmallRows.lean:190](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Arithmetic/Contracts/SmallRows.lean:190). `CosetPrep` now imports `SmallRows`, so its existing call is migrated automatically. This gives the small H gadget's lowering one natural owner and avoids importing the entire coset-preparation arithmetic backbone merely to lower an H call.
3. Replaced the old loop evaluation block inside `copyWindowTo_correct` with the shared Hoare-loop certificate. The original arithmetic model and semantic theorem statements remain.

No retained declaration was called obsolete solely because it was old or had few callers. No public arithmetic theorem, semantic backbone, or original prepared-row theorem was deleted.

## Validation

Direct Lean checks of the modified copying and small-row modules passed. The final `HoareLeaves.lean` direct check passed with all three endpoint clean gates and no warnings. Its log is [FormalRV-GE2021-HoareLeaves-direct-check.log](C:/Users/yezhu/AppData/Local/Temp/FormalRV-GE2021-HoareLeaves-direct-check.log). The parent agent coordinated normal dependency builds; this lane launched no Lake build and exported no `.olean` manually. The aggregate build belongs to the parent integration pass. The parent integration subsequently checked the `CosetPrep` import migration successfully, after replacing a stale reference in its shared basis helper with the existing `ExprLemmas` theorem.
