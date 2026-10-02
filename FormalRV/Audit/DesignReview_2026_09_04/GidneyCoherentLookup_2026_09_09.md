# Gidney2025 coherent lookup and caller admission — 2026-09-09

The general `lookupPP` source contract now preserves arbitrary coherent address
and output amplitudes, requires fresh physical release records, and has a checked
universal Hoare `Block`. Its actual parsed call is lowered with evaluated caller
arguments. Each executed lookup statement in `gLoop1` consumes this contract and
derives every callee guard from the loop's repaired source guard.

This closes the lookup implementation and that call edge. It does **not** close
`gLoop1`, Gidney2025's full outcome, or complete recursive contract coverage/use.
The caller must still establish the lookup input assertion as part of its loop
invariant and consume the adder and readout contracts afterward.

This checkpoint passed the full `Audit.Hoare` aggregate: 4,480 jobs, exit 0, in
`g25-coherent-lookup-aggregate-5.log`, after source-reader refresh. Direct checks
and dependency gates also pass. An earlier run was interrupted before completion;
the subsequent cache-read failure passed on retry. Neither incomplete run is
recorded as a successful aggregate.

The subsequent carry-free adder source contract is recorded in
[GidneyAdderContract_2026_09_09.md](GidneyAdderContract_2026_09_09.md).
`FullChainValidation.json` identifies the current final aggregate and scope.

## Proof path

1. `Semantic/LookupPPValue.lean` pins the actual `.prog` binders, assumes and
   ensures. It retains the existing arithmetic and workspace-cleanup facts.
2. `HoareLookupCoherent.lookup_pair` composes the maintained power-product,
   ANF table and measured-release actions for **both** indices of an outer
   product. It retains the physical release-record mixture. The arbitrary-family
   theorem follows by linearity and therefore includes off-diagonal terms.
3. `HoareLookupWriters` interprets the source's double sum, amplitude indexing,
   ANF value and bitwise XOR. Its two-way guard decoder connects the parsed
   numeric clauses with the implementation layout.
4. `HoareLookupContract.source_channel` proves the exact prepared source channel,
   including all release records. `prepared` forgets only records disjoint from
   the output assertion. `block` uses the existing locality/frame adapter to
   quantify over every input matrix satisfying the source assertion; it does
   not silently strengthen a basis-only prepared theorem.
5. `Semantic/LookupPPRow.lookupPP_call_lower` lowers the actual gadget call,
   including literal substitution of evaluated arguments, rather than assuming
   a body/environment correspondence. `parsed_call_contract` binds this command
   and the parsed source row to the same gadget definition.
6. `HoareLoop1LookupContract.lookup_contract_at_iteration` selects the actual
   lookup statement from the parsed `gLoop1` body, evaluates its window-specific
   table/record offsets, proves its guard at every `j < W1`, and applies `block`.
   It reuses the existing `ResourceProof.gL1Req` source binding. Its conclusion is
   the source pre/post triple at that caller statement.

All circuit actions reuse existing semantics. The new shared `Hoare/PairRange`
helper is the former GE2021 loop proof, moved to its common owner and still
derived from `Triple.range`. Common compute/release footprint proofs now live
in `GidneyEkera2021/HoarePowerProductSupport`; the CainXu interfaces delegate to
that owner. No language or interpreter change was made.

## Source repairs and review findings

| Finding | Change or remaining obligation |
|---|---|
| The old lookup row quantified over individual basis words. That does not constrain relative phases between different addresses. | Replaced by a double sum over arbitrary complex amplitudes in the actual `.prog`; the channel proof checks all basis pairs. |
| Lookup's local input omitted fresh physical release records. The measured implementation can read/toggle those wires. | Added their zero state explicitly to the source input and proved their normalized output mixture. |
| `gLoop1` did not imply `ppBase + 2^w1 ≤ cb`, even though each nested lookup requires it. | Added that clause to the parent source guard and proved window-specific record bounds. |
| `gLoop1` assumed only the exponent, accumulator, address and product registers. Its addend, carry and physical record bands were omitted. | Added their zero states to its source input. The complete loop must transport these obligations through every iteration. |
| `gLoop1` named `pyLoop1` in its result without requiring the supplied ANF table to implement `lookup1`. | Added equality between `lookupVal` and `lookup1` for every executed window and bounded address. Parent callers must discharge this new explicit source clause. |
| The old resource witness comment said every semantic precondition was checked. Its theorem proves only `SpecCost`, with `cb = 0`. | Corrected the comment. The witness remains a resource-column witness and is not claimed as a semantic-admissibility witness. |
| The old lookup exports exposed basis-prepared wrappers and body-only lowering, despite phase-sensitive callers. | Removed the unused `lookupPP_correct`, `lookupPP_row_from_the_parse`, `lookupPP_row_from_the_parsed_spec`, body-only lowering, its private-purpose variable-lookup helper, the unused `MxLC_lookupPP` ledger and three now-unused table-footprint lemmas. Repository-wide Lean reference searches found no surviving consumers. |
| Compute/release footprint proofs were duplicated under a paper-specific caller. | Moved their common implementation to one module; preserved thin public interfaces for existing callers. |
| Shared proof helpers and paper-specific source bindings have a broad dependency graph. | The aggregate rechecks substantial GE2021 and CainXu chains after this local refactor. Keep source bindings at the boundary and move reusable facts to common owners when their next consumer is added; do not copy the circuit semantics to avoid imports. |

The new loop table clause constrains implementation inputs to the intended
arithmetic. It is **not** a proof that the supplied table satisfies that clause.
Nor does a checked call-edge triple prove the surrounding loop's input handoff.
These distinctions are deliberate review boundaries, not implicit assumptions
hidden in the final outcome theorem.

## Remaining implementation blockers

- The full `gLoop1` adder/readout/coherent invariant is not discharged. Its
  deferred X-measurement phases must be retained when exponent values interfere.
- The current tail translation reads a dlog Z-readout mask and the wrong table
  pass for deferred corrections. The local author reference
  `Library/2505.15917/software/gidney2025-code/src/facto/algorithm/_detailed_example_code.py`
  accumulates masks from all first-loop passes, including the final pass. Both
  record selection and pass-specific table selection need to be corrected
  together, with matching resource formulas. This is a repository translation
  finding; it is not evidence of a bug in the author's published algorithm.
- Intermediate prime/tail pure-state rows need interfaces that retain the
  pending phase/record correlations. The coherent lookup proof alone does not
  establish those larger rows.
- Table-family and `ehLogD` assumptions must be connected to the concrete input
  instance. In particular, fixed six-prime tables are not automatically valid
  for arbitrary declared prime counts and widths.
- The gradient-based semiclassical QFT implementation and the final
  error-to-success argument remain necessary for the actual Gidney2025 outcome.
- The recursive inventory still distinguishes missing source rows, unproved
  implementations, and rows not yet consumed by their parents. Existing GE2021
  and CainXu endpoints do not certify every recursive edge.

For further coherent contract composition, reuse the polarization identity
already proved privately in `GidneyEkera2021/HoareSegCoh.lean`. A future shared
adapter can recover off-diagonal action from an arbitrary-amplitude source
contract and then combine it with existing locality/pair support. Do not infer
that action from basis rows. In particular, the local pure lookup assertion is
not automatically the marginal of an exponent/address entangled caller; that
handoff needs an explicit proof or the corresponding coherent extension.

Only `.prog` sources and Lean proofs/documentation were edited in this pass;
PPM generation and compiler work remain with their separate owner.
