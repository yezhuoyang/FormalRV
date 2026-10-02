# Placed comparator source contract (2026-09-11)

Follow-up: [correlated source-contract use](ComparatorCorrelatedUse_2026_09_11.md) now supplies the actual fourth-loop comparator with a spectator-preserving interface. The preceding input handoff remains open. The checkpoint below is historical.

**The comparator's placed parsed state contract is now proved and supplied at the actual
fourth-loop call, under every amplitude binder. Audit.Hoare passes 4,603 jobs, exit 0,
with 1,178 frozen inputs.** The preceding fresh-cell handoff remains checked.
The complete correlated input and surrounding conditional are still open.

Evidence: `tmp/comparator-placed-block-validation.json`,
`tmp/comparator-placed-block-inputs.json`, `tmp/comparator-placed-block-aggregate.log`.
Every frozen input hash and the exact import closure match after the build. The comparator,
caller and retained frame-helper checks total 49 clean-proof checks and 18 dependency gates.
The five canonical `.prog` hashes match the prior checkpoint; the earlier 37-reader source
refresh remains applicable. No `.qppm` changes or new basic semantics were introduced.

## What changed

`HoareComparePlacement.row off` is a structural transformation of the actual parsed `gCmpReq`.
It moves the state columns' data bands and fixes the explicit physical record band
`q[cb,cb+n)`. The unit, binders, requires, outcomes and resource fields are retained.
`row_zero` proves that offset zero is exactly the original parsed row. There is no replacement
spec with hand-written amplitudes or an assumed interpretation.

`HoareCompareWriters` now interprets the placed bands, basis assignments, complete amplitude
sum, comparison phase and owned wires at arbitrary offsets. The previous zero-offset proof
was generalized in place. The parsed `cmpCarry`, amplitude expression and bound are unchanged.
The placed assertion-shape lemmas cite the original parsed `source_assumes` and `source_ensures`.

`HoareCompareContract.block_at` proves `BlockAt` for those placed assertions, at spec fuel
`F+1`. It uses the existing coherent channel, normalized record-mixture marginal lemma and
`PreparedAt.block_of_avoids`. Its frame proof now covers spectators below and above the shifted
data. The original universal standalone `block` specializes this proof at zero, after deriving
layout from the original parsed requires. The original parsed standalone endpoint still checks.

`HoareLoop4Compare.parsed_contract` supplies the actual extracted, shifted call's successful
lowering and, for every amplitude table, its parsed guard and placed `BlockAt`. Physical offset
separation comes from the complete parent `StepGuard`, not an additional caller assumption.
The dependency gate requires this endpoint to cite the actual lowering, source guard,
geometry and proved placed contract. No comparator-correctness premise remains at this boundary.

## Review and interface findings

- **Physical record bands cannot be recognized by `Space.q` alone.** The source intentionally
  spells the comparator's fresh physical records as `q[cb,cb+n)`. A blanket quantum-band shift
  would move them. The new adapter fixes that exact parsed record shape and delegates every
  other band to the maintained `Band.shiftQ`. This is a comparator-specific syntax adapter,
  not a general record-inference algorithm. Other gadgets must not adopt its reserved-band
  convention without checking their source shapes and geometry.
- **Placement must reach the state assertions.** A proved shifted channel plus a zero-offset
  source Block did not supply the caller's contract. The new `BlockAt` closes that interface
  gap, preserving the original source expressions and all amplitude quantification.
- **Keep one interpretation and one frame proof.** Existing writer and contract proofs now
  take the offset parameter; no parallel zero-offset implementation is retained. The small
  original-band evaluation lemma is reused for the unchanged records and zero case. The
  locality proof checks both sides of the placed data and every fresh record.
- **Source guard and physical placement are distinct.** The transformed row keeps the source
  requires unchanged. `block_at` explicitly needs physical layout, and the actual caller proves
  it from its own parsed guard. No unchecked guard rewriting or hidden layout axiom is used.
- **A supplied child contract is not yet a complete parent handoff.** `BlockAt` consumes the
  placed source precondition; it does not establish that precondition from scratch cleanliness.
  In particular, `satisfiesKetStab` equates the owned marginal to the specified ket density.
  A coherent lookup can correlate its address and operand. The next composition must preserve
  those correlations through an explicit family proof or a proved contract-lifting rule.
  A basis-support argument or an independent marginal is insufficient. This is a remaining
  proof obligation, not a newly certified counterexample to the program or paper.
- **The other comparator is in `gUnloop3Step`.** Do not duplicate the completed forward
  `gLoop3Step` support proof; it has no comparator call.

## Remaining scope

The fourth-loop callee contract is supplied. Establishing its complete correlated input,
composing the conditional comparison/readout/phase corrections, and finishing the full step
and loop invariant remain open. The reverse `gUnloop3Step` caller also remains open.
The generic placed contract is available for it.

Full recursive contract coverage/use and Gidney2025's coherent outcome are not complete.
No additional complete gadget or source row is counted in this continuation. Missing source
rows remain Gidney2025 5, CainXu2026 21, GE2021 0; these are presence counts, not a count of all
unproved semantics. The aggregate still checks the existing CainXu and GE2021 endpoints.
