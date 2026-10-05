# Additional gadget contracts and legacy-code removal

This follow-up pass implements the request to delete obsolete proof paths and certify more actual gadget specifications through the shared interface. The surface language, program/specification bodies, generated `.qppm` files, interpreter, and basic quantum semantics are unchanged in this pass. One Gidney `.prog` comment was corrected after independent review; it had falsely claimed that `assumes` prepared classical record wires.

## Additional source-bound quantum contracts

Each endpoint includes elaboration/lowering of the actual gadget call and a contract on that same command. These certify the parsed quantum `assumes`/`ensures` columns within the stated domain; they do not certify every column of a `SpecBlock`.

| Source | Actual gadgets | Interface | Owner |
| --- | --- | --- | --- |
| Cain–Xu | `qclaInitP`, `qclaInitG`, `qclaCarry`, `qclaCarryInv` | Four binder-aware `Hoare.Block` contracts | `CainXu2026/HoareLeaves.lean` |
| GE requested draft | `holdCtrl`, `copyWindowTo` | Two binder-aware `Hoare.Block` contracts | `GidneyEkera2021/HoareLeaves.lean` |
| GE requested draft | `hadamards` | One explicit `Hoare.PreparedAt` contract | `GidneyEkera2021/HoareLeaves.lean` |
| Gidney | `scatterBand`, `gGradientPrep`, `ventCorrectAt` | Three explicit prepared-input contracts | Their existing `Semantic` modules, checked by `Gidney2025/HoareAudit.lean` |

`Block` accepts any matrix satisfying the parsed input assertion at each admitted binder assignment. It does not silently initialize unspecified wires. For `copyWindowTo`, the parsed assertion names the whole register, so this universal quantification does not itself establish an arbitrary coherent superposition of different input labels. The same caution applies when composing the Cain basis contracts across distinct binder assignments. Their existing pair-action proofs remain available for that stronger task.

`PreparedAt` states the stronger input restriction explicitly, including the existing preparation's zero initialization of unnamed wires. These four results must not be used as universal local-assertion contracts. No endpoint assumes its desired final output as a hypothesis.

Detailed lane records: [Cain](CainXuHoareLeavesPass.md), [GE](GEHoareLeavesPass.md), and [Gidney](GidneyHoareLeavesPass.md).

## One composition path, with the existing mathematics

The shared `Hoare/Cells.lean` adapters lift existing basis-row mathematics only after proving pair action, locality, cell consistency, input/output dimension bounds, and output-wire coverage. Binder-dependent obligations are checked inside each binder assignment. No new gate or matrix semantics is introduced.

GE copying now composes existing CX actions with `Triple.range`; its old public row theorem consumes that certificate. GE Hadamards uses a full-vector loop invariant and the existing uniform-band action theorem. Gidney H and Rz loops use the existing matrix products through `Triple.range`; `Triple.seq` joins the gradient loops at the same intermediate state. The vent reuses the existing generic `comAsc` loop and per-cell action. Cain reuses its existing row, pair-action, locality, and cell-decoding backbone through the shared lifting adapters.

## Deleted and consolidated code

- Deleted `QParamSpec/HoareChain.lean` (796 lines). Removed 18 rule aliases/identity pins, four duplicate bridges/pins, and the duplicate framing-fold proof found during independent review. The canonical state rules remain in `QParamSpec/Hoare.lean`.
- Retained the useful prepared frame/measurement helpers and meaningful controls in `QParamSpec/Hoare/PreparedComposition.lean` (389 lines). Its 16 clean gates remain in the audit dependency graph, with the framing-fold gate now checking the original `BasisMxLCFold.Frames_foldMap`. The one external caller of a deleted alias now uses the original `SpecTriple.seqBlind` rule. The retained `MxStep.range` now requires framing only for executed iterations (`k < n`), reusing that original fold proof. Its sole concrete caller was migrated. This compatibility module does not define a competing state calculus.
- Removed the unused Cain `Semantic/_probe.lean` scratch file.
- Removed four superseded Cain parsed-call wrappers after checking callers; their concrete satisfiability witnesses now call the retained semantic proofs/lowerings directly.
- Removed GE's unused prepared Hadamard wrapper. Moved `hadamards_lower` unchanged from the large coset module into `SmallRows`, and migrated the existing consumer import.
- Removed Gidney's obsolete bespoke vent recursion/lowering proof and stale record-input controls; replaced the old scatter wrapper with its explicitly prepared endpoint.
- Replaced misleading historical introductions in the three `Semantic/OutcomesChain.lean` modules. They now state that their final outcomes remain conditional or open and point at the current interface. Useful probability/regression mathematics remains.

No useful theorem was deleted merely because it was old. Caller searches preceded deletion, and retained theorem names and statements were preserved except where an existing contract was repaired or its layout hypothesis generalized as described below.

## Bugs and design issues exposed

1. **Stale vent assertion pins:** the old proof still claimed that the source input prepared a classical record tensor. The current source names only the target band. Fresh Lean checking rejected the old pin; the proof now matches the actual source. The separate vector-phase theorem keeps its explicit record assignment. The corresponding stale `.prog` comment has also been corrected; no parsed syntax or assertion changed. Numeric `Ctx.regs` conditions do not establish physical record-state agreement.
2. **Missing gradient call arguments:** the old wrapper used an empty argument list. The endpoint now lowers the actual declared `[g, gradBase]` call.
3. **Overstrong InitG layout helper:** the existing cell-consistency lemma excluded overlap with `qz + 0`, although the parsed generate row names only `qz + j + 1` for `j < n`. The helper now matches that actual footprint; both existing callers were migrated.
4. **Redundant proof ownership:** old rule aliases, parallel loop drivers, and convenience wrappers made the proof path ambiguous. Their removal leaves retained mathematical facts beneath the common interface.
5. **Coherence is a separate obligation:** six universal basis contracts do not, merely by that name, prove an algorithm's action on arbitrary superpositions of distinct labels. Pair-action/vector evidence must remain part of later coherent composition.
6. **Unbounded loop premise:** the retained measurement range rule asked for framing even after the loop ended and repeated `Frames_foldMap`. Its premise is now bounded, the duplicate proof is deleted, and the original helper supplies the frame composition.
7. **Stale coset helper reference:** the old coset basis proof still referenced the removed `BasisRail.foldl_setAt_false`. It now imports `ExprLemmas` and uses its existing `foldl_setAt_false_eq` theorem. Its misleading header, which called the zero input a superposition, is corrected. No mathematical statement changed.
8. **Stale empty-set lemma name:** the refreshed Cain outcome regression check referenced `Finset.not_mem_empty`, which is absent in the current dependency environment. The same contradiction is now discharged by `simp`; its statement and clean gate are retained.
9. **Reviewability follow-up:** Cain's private `carry_requires` decoder still uses positional conjunction projections. It is valid for the checked source but should eventually use named structural extraction when that decoder is next changed.

## Independent review

Separate reviewers checked the Cain/shared-cell lift, GE/source-call lowering and compatibility migration, and Gidney preparation loops. No soundness or source-alignment blocker was found. Their concrete findings led to deleting the duplicate framing-fold proof, bounding the measurement-loop premise, correcting stale source/interface comments, and explicitly recording the basis/coherence and prepared-input limits.

The Gidney leaves still depend on the large existing `SemanticProof` owner for useful mathematics and source definitions. The final audit reaches 37 source-binding modules, up from 30 in the initial pass. This is a remaining import-ownership cost, not a reason to duplicate those lemmas into smaller files. A future split should move declarations and migrate every caller, as this pass did for the GE H lowering.

## Remaining proof boundaries

The complex modular table action, coherent unlookup/phase correction, approximate QFT, and final Born-bound links are deferred. The existing full-program outcomes still depend on those obligations. The earlier [TableContracts.md](TableContracts.md) records the missing table semantics; this pass neither assumes them silently nor claims the full three Shor/resource endpoints are proved. The earlier successful IQFT footprint/resource results remain part of the aggregate.

## Validation

- **Fresh aggregate passed:** `python scripts/build/build_hoare.py` completed successfully with 3829 Lake jobs. All 37 reachable source-binding modules were refreshed. Every one of the 102 clean gates in the 23 new interface/audit files was accepted. These checks cover the initial migration plus this expansion; 34 gates were added in this pass.
- **Compatibility consumers passed:** a normal Lake build of GE `Semantic.CosetPrep` and all three `Semantic.OutcomesChain` targets completed successfully with 3876 jobs. The changed shared coset helper also rebuilt Cain's coset consumer. The old outcome statements remain conditional/boundary results, as their new headers explain.
- **Compiler consistency passed:** the built OCaml compiler's `progc --check` returned three byte-identical PPM artifacts, zero differences, and zero refusals. The only `.prog` change since the initial pass is the Gidney comment correction; all three `.qppm` hashes are unchanged.
- **Static checks passed:** no `sorry`, `admit`, new axiom, or `native_decide` in the 23 new Lean files; maximum line length 100; scoped `git diff --check` passed; no executable import of the deleted `HoareChain` remains. Existing dependency linter warnings remain visible.
- **Independent review completed:** the shared lift and all three lanes were reviewed separately for exact source alignment, actual use of the common rules, and scope/vacuity. Findings and limits are recorded above and in the lane notes.

[HoareExpansionValidation.json](HoareExpansionValidation.json) records commands, counts, selected input hashes, and the final logs. The previous `HoareValidation.json` remains the historical first-pass snapshot. Neither build is a claim that the entire dirty working tree or the complete fault-tolerant Shor/resource pipeline is verified.
