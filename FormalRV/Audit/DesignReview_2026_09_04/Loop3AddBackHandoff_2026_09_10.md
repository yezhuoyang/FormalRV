# Third-loop add-back input handoff — 2026-09-10

This continuation proves the handoff from the actual `gLoop3Step`
subtraction/readout pair to the next parsed `gidneyModAddBackRec` call's
source precondition. It preserves all three resources that the next call
needs: its clean flag, its scratch record band and its fresh persistent
record. The canonical `.prog` sources are unchanged.

It does **not** prove execution of the shifted add-back call, the complete
step, the outer loop, or Gidney2025's coherent outcome. No complete gadget
implementation or missing source row is counted as closed by this handoff.

## Checked proof path

The endpoint is
[`HoareLoop3AddBackHandoff.parsed_handoff`](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3AddBackHandoff.lean).
It does the following for every natural environment satisfying the parsed
parent `requires`, every array environment and all admitted pair operands:

1. Extracts the actual next statement from the parsed `gLoop3Step` body and
   pins its gadget name, arguments and `helpBase` embedding. The gadget
   lookup and formal parameter list are also checked.
2. Evaluates those call arguments in the same environment as the preceding
   pair. The environment now contains all 13 step parameters; the earlier
   four-parameter projection was sufficient only for subtraction/readout.
3. Derives the flag/record geometry from the existing parent guard. It does
   not accept an extra assumed separation or fresh-record handoff.
4. Combines the proved arithmetic pair with its frame preservation theorem.
   For `sum = (a+b) % 2^(ell+1)`, the actual command establishes the mapped
   writer of the add-back row's exact `assumes` column.
5. Proves the add-back row's actual `requires` and its sole source binder
   bound, with `b` instantiated to `sum`.

The input to this pair theorem still explicitly includes its operands,
carry zeros and fresh records. Establishing that input after the preceding
copy/lookup prefix remains part of the full-step proof. The parent guard
supplies geometry; it does not itself initialize any state.

The shared owner
[`HoareAdderReadoutChain.frame`](../Gidney2025/Semantic/Readout/Outcomes/HoareAdderReadoutChain.lean)
uses the maintained adder frame contract, readout frame and `Triple.seq`.
It preserves arbitrary caller cells outside the pair's data and record
footprints. The new endpoint consumes the previous source-bound pair
proof and this shared frame. No new quantum semantics or assumed command
correctness was introduced.

## Physical coordinates and source obligations

Let `sub = cb + 2^(2*w3) - 2*w3 - 1` and
`back = sub + ell + (ell+1)`. The proof establishes
`back = cb + 2^(2*w3) - 2*w3 + 2*ell` and
`back + (rslot-back) = rslot` under the parent guard.

| Resource | Physical location | State after the pair |
| --- | --- | --- |
| Add-back flag | `helpBase + 3*(ell+1) + 2` | zero |
| Add-back scratch | `[back, back+ell)` | all zero |
| Persistent record | `rslot` | zero |
| Helper read/carry rails | strides 0/2 inside `helpBase` workspace | all zero |
| Helper target rail | stride 1 inside `helpBase` workspace | `sum` |

Only the local quantum cells of the add-back source assertion are shifted.
Physical record coordinates remain absolute. The placement cutoff is
`3*(ell+2)`: using the preceding adder's smaller `3*(ell+1)` cutoff would
leave the flag unshifted. `placed_source_input` checks the entire writer
equality, including the singleton persistent record; it is not a check of
selected fields only.

## Review findings and next work

1. **Next-call admission is now supplied; next-call execution is not.**
   The existing standalone add-back proof composes copy, conditional adder
   and release at offset zero. Extend that source-contract path to the
   actual embedded call. Reuse `copy_cells`, `release_cells`, the placed
   measured-adder contract and existing shifted preparation actions.
   Preserve the persistent record through the conditional adder.
2. **General array environments matter.** The current pair and input
   handoff support arbitrary arrays. Several older constant-adder lowering
   lemmas use `[]`, whereas the surrounding lookup reads `Tanf`. Generalize
   the applicable lowering interface or establish its array irrelevance;
   do not constrain the real parent to an empty table environment.
3. **Avoid rebuilding monolithic wrapper semantics.** The shifted proof
   should consume the preparation/adder/unpreparation source contracts and
   compose their postconditions. Applying a whole-wrapper arithmetic lemma
   would leave the requested recursive contract use unproved.
4. **The full-step prefix and suffix remain open.** Copy/lookup must supply
   the pair input and preserve the future resources; the two final copies
   must discharge the complete parent output assertion.
5. **Outer-loop source repairs remain necessary.** The prior report records
   missing initialization, table agreement and final-window bounds/padding.
   This handoff does not repair those obligations or prove the invariant.
6. **Coherent phases remain a separate proof gap.** Support assertions at
   fixed operands do not establish the phase correlations across different
   operands and readout records. Those correlations must reach the coherent
   vent/prime/tail and final outcome proofs.
7. **The next-call environment must be complete.** Extending a caller proof
   using the old projected environment would silently evaluate newly used
   parameters such as `modulus` and `rslot` incorrectly. The actual argument
   equality is now part of the checked endpoint.

See the preceding
[arithmetic/source-interface report](Loop3ArithmeticHandoff_2026_09_10.md)
for the explicit outer-loop source defects and guard regression witness.
These are findings about this formal source, not a demonstrated defect in
the published paper.

Source presence remains GE2021 **33/0**, CainXu **50/22**, Gidney2025
**50/5** (reachable gadgets / missing rows). Complete recursive
implementation/use remains open even where a source row exists.

## Validation

The shared frame check passed 3,870 jobs. The frame/placement module check
passed 3,941 jobs, and the final source-handoff check passed 3,941 jobs.
`#verify_clean` and the dependency gates accept the new endpoint and its
shared proof path. A failed draft referred to a nonexistent `GadgetDef.width`
field and supplied the input density matrix where the postcondition needed
the output matrix. Both were corrected before the successful check.

The final `Audit.Hoare` aggregate passed **4,533 jobs**, exit 0, in
`loop3-back-handoff-aggregate-check-1.log`. All 47 selected frozen inputs match.
The check is recorded in `loop3-back-handoff-validation-status.json`
and the `loop3AddBackHandoff` entry of [FullChainValidation.json](FullChainValidation.json).
The source hashes match the preceding freshly elaborated checkpoint, so this
proof-only continuation does not require another source-reader refresh.
The frozen validation input set contains 47 files.
