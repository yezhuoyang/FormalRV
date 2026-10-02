# Complete third-step source contract — 2026-09-10

The complete `gLoop3Step` source Block now passes Lean under every parsed binder,
with all eight actual calls chained through their proved contracts. `Audit.Hoare`
passes **4,552 jobs**, exit 0. This closes **one existing gadget implementation**.
The outer-loop implementation/use and full coherent outcome remain open.

The target is `gLoop3Step` in the canonical `Gidney2025.prog`. Its exact
assumes/ensures already describe the lookup/add-back function and arbitrary
initial address, controls and target. This continuation changes no `.prog`,
`.qppm`, compiler, circuit body or basic semantic definition.

## What the proof connects

The eight actual statements are bound to their parsed gadget and lower at the
source's actual nesting depths. The first two copies select
`addr XOR (y + 2^w3*x)`. Lookup establishes the arithmetic operand while retaining
the other caller registers and all future arithmetic records. The measured
subtraction/readout/add-back segment updates the helper and preserves both
controls, the address and the cleared product workspace. The last two copies
restore the original address while preserving the complete updated helper.

The source requires supplies layout/admission. Its assumes supplies every fresh
cell: all helper rails, the add-back flag, the contiguous local record band and
the separate persistent slot. No zero record is inferred from a numeric bound.
The source ensures deliberately omits consumed records. The proof retains all
the registers it does declare.

The endpoint is `HoareLoop3StepContract.parsed_contract`, which returns the
actual gadget lookup, source-row name binding, successful body lowering, and
the full `Block` under all four parsed binders. Its callers provide the ordinary
context and `Tanf` binding; the source guard and binder bounds are discharged
inside `Block`. No child-correctness, whole-step implementation, state-handoff
or locality premise is added to that endpoint.

## Proof owners and trust boundary

- `HoareLoop3State` defines the complete caller cell list and proves its geometry
  and inclusion of lookup and later arithmetic inputs.
- `HoareLoop3Address` identifies the packed single source address with its two
  copied halves, including nonzero initial addresses.
- `HoareLoop3CopyState` frames the complete workspace through both copy pairs.
- `HoareLoop3Middle` instantiates the outside-register frame on the actual
  complete caller state; it retains the registers required by the reverse copies.
- `HoareLoop3Step` composes all eight statements through `Triple.seq` and
  equality of the maintained density semantics.
- `HoareLoop3StepValue` evaluates the nested source expression at sufficient
  symbolic fuel, reusing the maintained XOR, ANF and add-back evaluators.
- `HoareLoop3StepWriters` identifies the actual source input/output writers with
  the complete cell state, allowing only reordering of identical cells.
- `HoareLoop3StepContract` lifts that transition through the existing writer
  adapter and all parsed bounded binders.

Clean-proof and dependency gates require the child source contracts, complete
handoffs and canonical composition. They reject the monolithic
`MxLC_condAddPNCAt` dependency. Only the standard Lean axioms are allowed.

This is the authored **support** contract for every fixed binder tuple and
arbitrary caller matrix satisfying its input. It does not certify relative
phases across different x/y/b values. No coherent outcome proof is claimed.

## Review findings and cleanup

1. **Subchains were individually checked but lacked a common complete state.**
   The full rider/helper/product/record state now connects them. The exact
   source writers are interpreted only at the boundary.
2. **A source expression's arguments may themselves need evaluation fuel.**
   The maintained `lookupVal_value_at` assumes fuel-independent arguments;
   the parent uses a nested `bitXor` argument. The wrapper uses the existing
   call-congruence rule at the actual argument fuel and then the maintained
   evaluator. It does not assume the nested call evaluates correctly at zero
   fuel or use a fixed small numeral for parametric widths.
3. **A reusable cell extension helper remains in a loop-specific module.**
   The new proof reuses `HoareLoop1CopyCells.extend_cells`. Moving this helper
   into the shared cell interface would improve ownership, but no duplicate
   implementation or unrelated refactor was introduced here.
4. **An unused corrupted artifact was present.** `HoareLoop1State.lean` was an
   untracked 9,131-byte file consisting entirely of NUL bytes. A scan of 3,192
   Lean/program files found no other such file. It had no imports, references
   or compiled artifact and was absent from the frozen dependency checkpoint.
   It was removed under the authorized legacy cleanup. Its exact original
   bytes remain at
   `C:/Users/yezhu/.codex/scratch/formalrv-loop3-full-state/HoareLoop1State.zero-bytes.before`.
   The maintained first-loop owner remains `HoareLoop1Invariant` /
   `HoareLoop1Contract`; no checked proof dependency was removed.
5. **The outer-loop defects remain distinct from this local row.** The full
   `gLoop3` input/invariant still needs helper initialization, future records,
   table agreement with intended modular multiplication, and final-window
   clipping or explicit padding ownership. The local step guard alone cannot
   establish those outer obligations.

## Remaining work

Consume this step Block at every actual outer-loop call after repairing its
input/table/window interface and proving a complete invariant. Then preserve
measured record/data phase correlations through the reverse loop and the
coherent prime/tail path. Gidney2025's final outcome implementation and complete
recursive contract coverage/use remain open. CainXu's canonical endpoint and
standalone `cxModExp` remain checked under their parsed requirements; this
continuation closes no additional CainXu row.

Source-presence counts remain GE2021 33 reachable / 0 missing, CainXu 50 / 22,
and Gidney2025 50 / 5. A new proof of an existing row does not reduce those
counts. No claim about the overall half-gadget proof target follows from them.

## Validation

The direct source-contract check passes **4,013 jobs**, exit 0, in
`loop3-step-contract-check-4.log`. The final aggregate passes **4,552 jobs**,
exit 0, in `loop3-step-aggregate-check-1.log`. All **74** selected frozen
inputs match `loop3-step-validation-inputs.json`. Every prior frozen proof
and source input is unchanged; the aggregate gains the new contract import.
All five canonical source hashes match the last fresh reader checkpoint,
`loop3-arithmetic-fresh-aggregate-check-1.log`. The source inventory is unchanged.

The result is recorded in `loop3-step-validation-status.json` and the
`loop3StepContract` object of [FullChainValidation.json](FullChainValidation.json).
Clean/dependency gates pass. The eight new modules contain no admitted
proofs, custom axioms or native decision shortcuts and respect the 100-column
style. No previous theorem signature or source contract was weakened.
