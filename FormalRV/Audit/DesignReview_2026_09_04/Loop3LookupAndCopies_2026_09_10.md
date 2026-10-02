# Third-loop lookup, copies and arithmetic frames — 2026-09-10

The actual `gLoop3Step` lookup now establishes the input of the proved
subtraction/readout/add-back chain. Both initial copies also compose through
their parsed contracts, and the two reverse copies restore arbitrary initial
address halves. The arithmetic segment preserves caller registers on either
side of its helper workspace, with the measured adders' fresh records explicit.

These are checked subchains of the canonical `.prog`. The complete
`gLoop3Step` source Block, the outer-loop implementation and Gidney2025's
coherent outcome are still open. No `.prog`, `.qppm`, compiler, numerical
definition or circuit body changed in this continuation. No additional
standalone gadget implementation or missing source row is counted.

## Source contracts actually consumed

| Actual statements | Checked consequence | Source proof dependency |
| --- | --- | --- |
| 1–2: dlog and residue copies | Both controls retained; the corresponding address halves are XORed with their controls | Parsed coherent `cxCascade` Block, specialized through the existing cell adapter |
| 3: `lookupPP` | Actual caller lowering and all callee guard clauses; coherent row and its fixed-operand consequence | Parsed coherent `lookupPP` Block and its existing cell adapter |
| 3–6: lookup, subtraction, X-readout, add-back | The lookup word supplies the arithmetic operand; complete arithmetic input frame survives lookup; exact final add-back writer follows | All four child source contracts and `Triple.seq`/`Triple.frame` |
| 4–6: measured arithmetic | Outside caller cells survive, including cells before the shifted helper | Maintained preparation, adder, readout and flag-release frame proofs |
| 7–8: residue and dlog uncopies | Both controls retained; arbitrary bounded initial address halves restored | Same actual parsed cascade contracts, reversed call order, proved XOR cancellation |

Every one of the eight direct call occurrences now belongs to one of these
proved subchains. This does **not** yet prove that their entire source-state
assertions connect across all three subchains.

## Proof owners

- [`HoareLoop3LookupContract`](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3LookupContract.lean)
  extracts statement 3 and its actual arguments. `StepLayout` derives the
  copy-window and lookup geometry from the existing parent `requires`.
  `parsed_contract` consumes `HoareLookupContract.block`; `parsed_cells`
  consumes that exact row through `HoareLookupCells.source_cells`.
- [`HoareLoop3LookupArithmetic`](../Gidney2025/Semantic/Loops/Loop3/State/HoareLoop3LookupArithmetic.lean)
  extracts statements 3–6. Its `frame_disjoint` and `handoff` prove that lookup
  preserves the target, carries, add-back flag and all later fresh records,
  and that the looked-up read rail supplies the arithmetic operand.
  `parsed_triple` reaches add-back's exact parsed `ensures` writer. It accepts
  arbitrary `Tanf` array environments with the explicit source-array binding.
- [`HoareLoop3CopyContract`](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3CopyContract.lean)
  supplies coherent source contracts for both copy geometries and both
  inverse occurrences. Their physical admission follows from `StepLayout`;
  no callee-correctness or extra callee-guard premise is introduced.
- [`HoareLoop3CopySequence`](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3CopySequence.lean)
  composes statements 1–2 and 7–8. `opposite_avoids` proves the opposite
  control/address window survives each call. `parsed_sequences` handles
  nonzero initial address halves, using `xor_cancel` rather than assuming
  that copying into the address always starts from zero.
- [`HoareLoop3ArithmeticFrame`](../Gidney2025/Semantic/Loops/Loop3/Locality/HoareLoop3ArithmeticFrame.lean)
  preserves an explicit outside list through statements 4–6. The input
  contains the first and second adders' fresh scratch sub-bands. The first
  adder/readout preserves the second adder's records before they are used.
  `parsed_framed` returns the exact source output writer together with the
  preserved list. The caller must supply the list's stated physical geometry.

The aggregate imports these owners. Clean-proof gates require only standard
Lean axioms. Dependency gates require the actual parsed contracts and
canonical sequencing rules; arithmetic gates reject reliance on the
monolithic `MxLC_condAddPNCAt` implementation.

## Interface defects repaired and review findings

1. **A complete callee proof was not being used at the third-loop call.**
   The maintained coherent lookup implementation was already available.
   The new caller theorem supplies the actual arguments, source context,
   lowering and admission, and the sequence consumes its result. There is
   no second lookup circuit proof.
2. **Numeric layout was being confused with initialized state.** Lookup
   needs fresh local records, and the later measured calls need different
   fresh records. The sequence explicitly retains the latter through lookup.
   The guard proves bounds/disjointness; it does not manufacture zero cells.
3. **The placed conditional-adder frame was unnecessarily one-sided.**
   Its old interface only admitted cells after the data workspace, preventing
   use for the earlier dlog/residue controls. The shared implementation now
   proves `frame_outside`, allowing either side. The existing `frame` theorem
   remains with its original signature as a specialization.
4. **Add-back had no complete outside-register frame.** The new
   `HoareModAddBackPlacement.frame` composes the existing copy, generalized
   conditional frame and release locality. The remote persistent record is
   excluded explicitly; the scratch remains at its absolute address.
5. **Zero-only address cancellation would be too weak for the authored row.**
   `gLoop3Step` quantifies over arbitrary `addr`. The copy-sequence theorem
   proves cancellation for arbitrary bounded high and low halves. Their
   identification with the parent's single packed `addr` binder is still a
   required source-writer handoff.
6. **Source-row presence, individual call use, complete composition and
   coherence are different claims.** All direct calls now have consumed
   contracts in subchains, but this continuation does not close the whole
   step or establish relative phases across different x/y/b binders.
7. **The earlier outer-loop source defects remain.** Initial helper/fresh
   records, table agreement with intended multiplication, and final-window
   clipping or padding still need source repair and an invariant. The local
   step guard admits the copied windows; this alone does not show an outer
   register owns every final-window cell. See the
   [earlier arithmetic review](Loop3ArithmeticHandoff_2026_09_10.md).

The two existing shared modules preserve all 16 preceding theorem signatures.
The conditional frame is generalized by reusing its proof, with the old
entry point retained. Add-back gains a frame theorem without changing the
earlier source-contract or lowering proofs. New modules are caller adapters,
state handoffs and canonical compositions; no new basic semantics is added.

## Exact next gap

To discharge the whole `gLoop3Step` source Block:

1. Interpret its actual input/output writers once, including the contiguous
   local record band and the separate persistent slot.
2. Identify the two copied address halves with
   `bitXor(2*w3, addr, y+2^w3*x)` and preserve the helper/record workspace
   through both copies.
3. Retain the two controls, lookup address and cleared product band through
   the lookup/arithmetic middle. The proved outside arithmetic frame provides
   the needed locality, but its complete source-list instantiation is pending.
4. Feed the preserved controls/address into the proved reverse copy sequence,
   retain the updated helper, and derive the entire parent output writer.
5. Lift that composed cell proof through the existing basis-writer adapter
   under every parsed binder. Then consume it in the repaired outer invariant.

The later coherent prime/tail and final success proof still needs the
record-dependent phase correlations, not merely the fixed-binder support
contracts proved here. CainXu's canonical endpoint remains checked under its
parsed requirements; its remaining recursive rows/use were not changed.

Source coverage is unchanged: GE2021 **33 reachable / 0 missing**, CainXu
**50 / 22**, Gidney2025 **50 / 5**. These are source-presence counts only.

## Validation

The final targeted build passes **3,955 jobs**, exit 0, in
`loop3-composition-check-2.log`. It checks all five new modules and both
shared frame changes with clean-proof and dependency gates enabled.

The final `Audit.Hoare` aggregate passes **4,543 jobs**, exit 0, in
`loop3-lookup-aggregate-check-1.log`. All **64** frozen proof/source inputs
match `loop3-lookup-validation-inputs.json`. All five canonical source hashes
match the preceding fresh source-reader checkpoint, so the checked source
inventory remains applicable. The result is recorded in
`loop3-lookup-validation-status.json` and `loop3LookupAndCopies` in
[FullChainValidation.json](FullChainValidation.json).

`loop3-lookup-interface-preservation.json` checks all 16 preceding theorem
signatures in the shared modules. The five new modules contain no `sorry`,
custom axiom or `native_decide`; their lines also meet the Lean skill's
100-character limit. The separate parser round-trip issue was not revisited.
