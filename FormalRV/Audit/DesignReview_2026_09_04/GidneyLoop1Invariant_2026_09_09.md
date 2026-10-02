# Gidney2025 complete first-loop invariant — continuation notes

This continuation follows `GidneyLoop1Composition_2026_09_09.md`. The target remains
the parsed `Gidney2025.prog`; no PPM source or compiler changes belong to this work.

## Result

The complete first-loop invariant and the actual parsed `gLoop1` assumes/ensures
row are now proved. `HoareLoop1Contract.block` handles every source `i/y/x0`
binder under its own requires. `parsed_contract` joins that proof to the source
gadget lookup, matching unit name and successful lowering of its actual body.
There is no remaining callee-correctness or intermediate-state premise in this
endpoint. Parameter values, array bindings and the source requires remain explicit.

This closes the basis-writer state contract. It does not close Gidney2025's
coherent outcome theorem or certify every recursively reachable contract.

## Proof path

- `HoareCascadeCells.source_cells` consumes the original coherent cascade source row
  at its packed Dirac amplitude. It derives fixed-register support through the existing
  shared Kraus support adapter, without a second circuit-action proof.
- `HoareLoop1CopyCells.parsed_registers` supplies both actual parsed copy calls and
  proves their state handoffs: prepare the padded address from the exponent window,
  then erase it when the same exponent/address relation is restored. Both operations
  preserve the entire exponent. `window_lt` proves that final-window padding is zero;
  it does not assume that the circuit reads nonexistent exponent padding.
- `HoareLoop1Frame.parsed_pair_framed` consumes the existing parsed adder/readout
  composition and preserves arbitrary caller cells outside its data/current-record
  allocation. Its adder frame explicitly requires fresh own records.
- `HoareLoop1Frame.parsed_pair_rider` discharges those frame conditions for the whole
  exponent, padded address, product workspace and every future record slot.
- `record_end` and `rider_record_separation` connect the decreasing future-record
  allocation to the actual source's per-trip stride.
- `HoareLoop1FramedUpdate.parsed_update` composes the real lookup, adder and
  readout, retaining the exponent, address, product workspace and future records.
- `HoareLoop1Handoff.prepared_input` establishes all the middle segment's inputs
  from the complete caller state. `copy_state` retains the caller workspace
  through each actual copy.
- `HoareLoop1Lowering.body_lower` proves successful lowering of the actual source
  loop in its parent environment, with the five calls at their real nesting depths.
- `HoareLoop1Invariant.iteration_triple` consumes all five call contracts through
  `Triple.seq`; `loop_triple` uses `Triple.range`. The accumulator recurrence
  agrees with the maintained `windowSum` model.
- `HoareLoop1Contract.input_mem` connects the parsed assumes to the initial
  invariant. `result_value` evaluates the actual parsed `pyLoop1` expression through
  the existing source evaluator; `output_mem` establishes the declared ensures.
  The full `block` theorem handles all three parsed binders, and `parsed_contract`
  binds it to the actual gadget and its successful lowering.

At the start of trip `j`, the invariant carries the original whole exponent,
the accumulated value modulo `2^D`, zero address/product/operand/carry rails,
and the fresh record suffix beginning at `cb + j*recordStride`. At the end of
the trip, the address and operand are clear, the accumulator has increased by
the source-required lookup value, and only the next fresh record suffix remains.
At `W1`, the record suffix is empty. Past measurement records are not claimed clean.

## Validation

**Final `Audit.Hoare` aggregate: 4,503 jobs, exit 0**, in
`g25-loop1-complete-final-aggregate-1.log` (`LEAN_NUM_THREADS=4`). All 46 frozen
code/source hashes in `g25-loop1-complete-final-validation-inputs.json` match
after the build. This includes the final source-bound endpoint and removal of an
unused duplicate invariant definition. Clean-axiom and dependency gates passed.

The earlier `g25-loop1-complete-aggregate-1.log` checked the endpoint before that
cleanup; its input-drift status prevents treating it as validation of the final
files. The final aggregate above supersedes it.

All five tracked `.prog` hashes match the preceding successful fresh-source
build. No source-reader refresh is needed for this proof-only continuation.
Source inventory is unchanged: GE2021 33/0, CainXu2026 50/25, Gidney2025 50/22
(reachable gadgets / missing rows). Row presence is distinct from implementation
proof and from actual consumption by a caller.

## Design findings and proof boundaries

1. Callee admission and a universal callee contract do not establish caller state
   handoffs. The previous copy endpoint proved admission; the new endpoint actually
   consumes the contract to derive the full register transition.
2. A loop invariant carrying only the modular accumulator loses the physical
   preconditions for later calls. Future measurement records must remain clean,
   while already consumed records must be omitted. The invariant carries exactly
   the unconsumed suffix rather than asserting that past measurements reset records.
3. The adder's locality theorem is conditional on its own fresh records. A generic
   untouched-wire claim cannot silently replace that premise. The pair-frame proof
   extracts it from the actual source input before applying maintained locality.
4. Copying `min(w1,m-j*w1)` bits differs from copying a padded `w1`-bit exponent
   register. The proof keeps the real clipped circuit, derives zero high address
   bits from the bounded exponent, and preserves all untouched exponent bits.
5. Fixed-register support does not prove relative phases across different exponent
   values. The complete basis-writer `gLoop1` proof does not by itself close the
   coherent Gidney2025 outcome. The measured phase/record relation must still be
   established through an appropriate source assertion and existing semantics.
6. Existing call-lowering facts sometimes use the same environment for elaboration
   and final lowering. A whole unrolled loop lowers under the parent environment;
   the new shared `toBaseCom_env_congr` justifies the bridge for ground circuits.
   It reuses the maintained groundness and literal-expression facts; it defines
   no new execution semantics.
7. Reuse search found a confirmed unrelated legacy build failure in
   `QParam/Ex4_CtrlInvEmbed.lean`. Its examples about shifted classical slots
   disagree with the maintained lowering, whose record addresses remain absolute.
   The combined `g25-loop1-handoff-build.log` records these failures, including
   `toBaseCom_embed_cif_slot_is_shifted` and `both_shift_keeps_classicalOK`.
   The attempted import was removed. The canonical proof instead depends directly
   on `GateLangLower` and its current definitional equation. No successful build
   is claimed for that failed combined log, and the legacy examples were not edited.

## Remaining work

- The actual coherent prime/tail implementation must establish the measured
  phase/record relation across distinct exponent inputs and consume the appropriate
  source contracts. Universally quantified basis rows do not provide that relation.
- The Fourier measurement, table-to-instance connection and final success estimate
  still need to be joined to Gidney2025's actual circuit. This continuation supplies
  no assumed final outcome or probability estimate.
- Complete recursive source coverage, implementation discharge and caller use remain
  open across the papers. The `gLoop1` proof closes one actual loop row and consumes
  its five direct calls; it does not certify the whole recursive call graph.
- `gLoop2Step`'s missing fresh-record input remains an audit concern. Its actual
  dirty-record action needs checking before a repair is justified. No counterexample
  to that whole gadget or claim against the published paper is asserted here.

No language syntax, axioms, admitted proofs or replacement execution semantics were
added. No `.qppm`, `.sysprog`, or compiler files were edited. Completed theorems have
clean/dependency gates; the final aggregate includes the promoted endpoint.
