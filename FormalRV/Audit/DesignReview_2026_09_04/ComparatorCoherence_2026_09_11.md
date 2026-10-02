# Comparator coherence repair (2026-09-11)

**Follow-up:** The universal coherent comparator Block and descending invariant are now proved. See [the current contract checkpoint](ComparatorContract_2026_09_11.md). The remaining-obligation statements below describe the earlier repair checkpoint.

**Audit.Hoare passes 4,594 jobs, exit 0**, with 1,169 frozen inputs and exact import closure
matching. All 37 affected source readers were refreshed. The two changed proof modules with
explicit gates pass 32 clean-proof checks and four dependency gates, using only standard axioms.
Evidence: `tmp/comparator-attempt-2-validation.json`, its input manifest and aggregate log.

## Confirmed defect

The previous `gidneyCompare` called the adder's `gidneyMeasReverse` without the adder's preceding
`finalCxCascade`. That reverse sweep corrects an AND-NOT temporary value. The comparator instead
has an AND value after undoing carry propagation. Its outcome-one correction leaves a sign
depending on the read bit. Different coherent inputs can therefore acquire different signs
conditioned on a measurement record.

`HoareCompareRelease.lean` checked the complete old parsed command at `n=2`, `cb=9`, `dim=11`.
The normalized input is `3/5 |a=0,b=0> + 4/5 |a=2,b=0>`, with all carries, the flag, and both
records zero. Both operand pairs have comparison carry zero. After discarding the record values,
the old output is `9/25 |0><0| + 16/25 |2><2|`: the input's off-diagonal entry `12/25` has vanished.
Resetting records in this diagnostic computes the data marginal with zeroed record wires; it is
not part of the proposed circuit repair.

Before editing the source, Lean accepted all 17 clean-proof checks and both dependency gates,
including the actual parsed lowering and input validity. The old source hash and body are saved
in [the archived source snapshot](ComparatorLegacySource_2026_09_11.json); the old body remains
solely as a regression witness.

This establishes a bug in this repository's circuit transcription. It does not establish a bug
in the published paper.

## Circuit and specification changes

The canonical `.prog` now inlines one descending loop that undoes carry propagation and uses
ordinary AND release: `H; measure; when record: CZ(read,target); X(carry)`. The existing AND-release
pair theorem supplies its local coherent semantics. The adder's correct AND-NOT reverse sweep
remains available for addition.

The comparator row now quantifies an amplitude family over both operands. It explicitly requires
fresh records and separation between the data/flag footprint and the record band. Its old
basis-only phase expression could not express the intended relative phase: on each separately
quantified basis state, that scalar is a global phase and disappears in the density matrix.

Two incorrect X gates are removed per release. The Clifford formula therefore changes from
`13*n-3` to `11*n-3`; Toffoli, T, measurement, and rotation counts do not change. Previous resource
notes had treated the disagreement as solely a count error and raised the bound to fit the
incorrect circuit. Matching a count to a circuit does not establish that circuit's semantics.

## Remaining proof obligations

The corrected normalized regression, abstract-width resource proof, refreshed source readers,
and aggregate audit pass. The universal coherent comparator Block still needs the
descending carry invariant and arithmetic comparison-phase identification. The higher caller
must supply its coherent operands, flag, fresh records, and table identities to that Block.
Neither source-row presence nor this regression closes the complete fourth loop or Shor outcome.

The refreshed checked inventory finds 48 reachable Gidney gadgets and five missing source rows.
`gidneyMeasReverse` and `gidneyMeasLastRev` are no longer reachable from the program after this
repair; the two lower reverse cells remain reachable through addition. The standalone definitions
and their proofs have not been deleted or counted as new progress. CainXu remains at 50 reachable
gadgets and 21 missing rows; GE2021 remains at 33 and zero missing rows.

## Proof route and interface lessons

Use `HoareForwardSource.forwardGate`, `forward_command` and `gateCom_pair` for the coherent forward
prefix. The existing ripple-adder `gidney_adder_forward_faithful_full_fwd_rev_eq_one` is a reference
for the true unitary inverse; the existing AND-release pair theorem is the replacement rule when
the relevant carry was computed into zero. The descending invariant should match the remaining
forward prefix, with already released carries zero and processed records an independent mixture.
Then transport the existing arithmetic carry facts to `cmpCarry`, lift by `family_channel_mix`,
and bind the complete Block to the new parsed row. Do not introduce another channel semantics or
infer coherent correctness from the adder's basis-support theorem.

Concrete arithmetic reuse points are `Gidney.propagation_step_invariant_holds` in
`Arithmetic/RippleCarryAdder/ClassicalBridge/PropagationInvariantBackbone.lean`,
`gidney_last_bit_post_state_in_bits` in the adjacent `InputEval.lean`, and
`Adder.sumfb_eq_testBit_add` in `SumfbTestBit.lean`. The source definition of `cmpCarry`
is the overflow test `2^n <= a+b`. At bit `n`, the bounded operands have zero input bits,
so the sum-bit bridge identifies their carry with the overflow bit. This still needs a
checked transport from the actual forward gate action; listing these helpers is not a proof.
For cancellation of the unchanged CX/CCX gates, reuse `applyNat_reverse_cancel` from
`Shor/GidneyInPlace/Gate/Def/GateReversible.lean`.

Review follow-up: `SumfbTestBit.lean` still contains a historical docstring above
`Adder.sumfb_eq_testBit_add` claiming that its generalized helper has a new `sorry`.
The current helper has an explicit induction proof. Move obsolete implementation-status
history out of theorem documentation; it obscures the present trust boundary. This file
was inspected but left unchanged during the frozen aggregate recheck.

`gidneyMeasReverse` is a misleading reusable name: its phase correction belongs to addition after
the final CX layer. A future naming cleanup should make that purpose explicit and distinguish it
from the measured inverse of forward carry computation. Renaming requires updating the parsed
bindings and consumers together, not introducing a second compatibility implementation.

The regression file now imports the forward source interface directly; its unnecessary dependency
on the complete reverse-sweep interface was removed. Resource checks remain explicitly separate
from semantic discharge, including the resource-only width-four witness with overlapping `cb=0`.

The resource files use the shared `ResourceProof` declaration namespace, which does not match
their `Resource/Gradient`, `Resource/Loop3` and `Resource/Tail` module paths. The validation reporter
initially assumed those names matched and would have undercounted accepted proofs. It now checks
the exact theorem names. Tooling should record module ownership and declaration names separately;
deriving one from the other is an avoidable source of agent mistakes in this layout.

No `.qppm` files are involved in this repair.
