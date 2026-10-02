# Coherent comparator contract (2026-09-11)

Follow-up: [caller placement and fourth-loop fresh handoff](ComparatorPlacement_2026_09_11.md) are now checked. The checkpoint below is historical.

**The complete `gidneyCompare` pre/postcondition row is proved against the parsed canonical
`.prog` gadget. Audit.Hoare passes 4,599 jobs, exit 0, with 1,174 frozen inputs.**
The exact import closure and every frozen input hash match after the build. The five canonical
`.prog` hashes are unchanged from the previous checkpoint, so its 37-reader source refresh
remains applicable. The comparator modules and relocated frame helper pass 37 clean-proof
checks and 11 dependency gates; only standard Lean axioms occur.

Evidence: `tmp/comparator-contract-validation.json`, `tmp/comparator-contract-inputs.json` and
`tmp/comparator-contract-aggregate.log`. The previous circuit repair and its counterexample
remain documented in [the earlier review](ComparatorCoherence_2026_09_11.md).

## What is now closed

`HoareCompareContract.block` proves the actual parsed `gCmpReq` with no circuit-correctness or
interpretation premise. Its context premises identify the natural values of `n`, `cb` and
`dim`; it derives every layout condition from the parsed `requires` clause. Quantification over
amplitudes comes from the parsed binder. The result applies to arbitrary caller density
matrices satisfying the source precondition, with unmentioned spectators handled by the shared
frame rule. It does not assume that the caller supplies exactly the prepared state.

`HoareCompareContract.parsed_contract` additionally supplies the gadget lookup, matching spec
unit name, and successful `elabAt`/`toBaseCom` lowering of the actual source call. It uses circuit
fuel 16 and spec fuel `F+1`. The circuit-fuel bound is independent of the word width. The
current call adapter is the identity placement with the named arguments and empty array
environment; extending the adapter to the parents' shifted calls is still required.

For all admitted widths, the command restores both operands, every carry and the flag, applies
the relative phase `(-1)^cmpCarry(n,a,b)`, and leaves an independent uniform mixture of its fresh
measurement records. The postcondition omits those records. The proof uses the existing
`forgetRest_normalized_mix` lemma to interpret that omission exactly.

One complete gadget contract is newly discharged. Source-row presence is a separate inventory:
the five missing Gidney rows and 21 missing CainXu rows do not change merely because an existing
row has now been proved.

## Review the proof in this order

1. `HoareCompareSweep.cell_inverse_pair` reuses the existing ordinary AND-release pair theorem.
   The forward cells are the maintained first/interior/last adder cells, and CX/CCX cancellation
   uses the maintained reversible-gate inverse theorem.
2. `prefix_inverse_pair` proves the complete descending invariant. The state is a remaining
   forward prefix; each released carry is zero and each processed record is an independent
   mixture. The invariant is about off-diagonal matrix entries, so it retains coherence.
3. `final_carry_overflow` transports the existing forward-adder invariant and
   `Adder.sumfb_eq_testBit_add` to the source overflow predicate. `compare_family` then proves
   the action for arbitrary finite amplitude families, including all cross terms.
4. `HoareCompareSource.parsed_lower` connects this command to the exact parsed gadget body.
   It uses the shared sequence and loop lowering lemmas. `HoareCompareWriters` checks the
   parsed binder, precondition, postcondition, bands, packed operands and `cmpCarry` definition.
   Its `family_density` identifies the actual source assertion vectors with the coherent family.
5. `HoareCompareContract.source_channel`, `prepared`, and `block` assemble the source row through
   the maintained preparation and caller-frame interfaces. Dependency gates require the
   endpoint to cite the source row, both parsed assertion shapes, the coherent implementation,
   and `PreparedAt.block_of_avoids`.

The old/new normalized regression in `HoareCompareRelease` now imports the same `compareCell`
definition used by the universal proof. There is no second repaired circuit implementation.
The historical faulty circuit remains only as a regression witness, clearly distinct from the
production command. The earlier abstract-width resource proof remains checked.

## Interface and maintainability findings

- **Successful lowering does not imply a ground elaborated AST.** The old forward-adder
  lowering succeeds at fuel 8 while leaving evaluable arithmetic expressions in a last
  primitive. Therefore `elab_ge_of_ground` cannot be justified by that lowering result. The new
  proof lowers at the actual child fuel 14 instead of asserting a false groundness premise.
- **Large definitional conversion is fragile.** A conversion over the complete comparator
  elaborate reached 1,500,000 heartbeats. Replacing it with the parsed gadget-definition lemma
  and explicit sequence/loop lowering passed the module build in 33 seconds. Prefer these
  compositional interfaces to whole-program definitional reduction.
- **A general frame lemma lived in a paper-specific lookup file.** The exact existing proof was
  moved to `QParamSpec/Hoare/GateAvoids.lean` as `ComAvoids.gateCom`. Both CainXu's lookup support
  and the Gidney comparator use it. The old declaration was removed; no compatibility copy or
  new semantics was introduced. This also removes a needless dependency of the Gidney
  comparator contract on CainXu's complete lookup proof.
- **Source expressions must be interpreted, not replaced.** The contract checks the parsed
  nested amplitude/phase expression and the exact source `cmpCarry` definition before applying
  the channel theorem. A basis-only phase row would still be inadequate for this task.
- **Keep proof layers distinct.** A parsed row, successful lowering, prepared-state channel,
  arbitrary-caller Block, and actual parent handoff establish different things. The new files
  separate these concerns while keeping a single circuit and shared semantics.

## Remaining work and concrete next calls

The two parent sites are `gidneyCompare(f+1, cb + 2*(2^w4 - w4) + 3*f) @ shift(accBase)`
in the fourth step, and `gidneyCompare(ell+1, cb + 2*(2^(2*w3) - 2*w3 - 1) + 3*ell + 3)
@ shift(helpBase)` in the third step. The current standalone contract is ready to supply their
callee row, but the following work is not claimed complete:

1. Generalize the lowering/placement adapter to their evaluated arguments, caller arrays,
   shifted qubit bands and unchanged record addresses, reusing the existing placement rules.
2. Derive the coherent caller input and output handoffs, including fresh records, clean
   carries/flag, table identities and the earlier conditional comparison lookup. Consume the
   parsed Block through the canonical call/sequence rules.
3. Complete the higher step/loop invariants, all recursive source contracts and their actual
   use, and the full coherent Gidney2025 outcome proof.

The source inventories remain: Gidney2025 48 reachable gadgets / 5 missing rows; CainXu 50 / 21;
GE2021 33 / 0. Missing rows are not a count of all remaining semantic obligations.
No claim about a defect in the published paper follows from the repository repair.
No `.qppm` files were edited.
