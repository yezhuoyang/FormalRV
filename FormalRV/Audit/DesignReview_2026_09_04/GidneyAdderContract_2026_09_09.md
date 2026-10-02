# Gidney2025 carry-free adder contract — 2026-09-09

This is the standalone-adder checkpoint. The subsequent shifted caller, readout and
sequential handoff work is recorded in
[GidneyLoop1Composition_2026_09_09.md](GidneyLoop1Composition_2026_09_09.md).

`gidneyAddNoCarry` now has an explicit arithmetic spec in `Gidney2025.prog`.
The universal `HoareAddNoCarry.block` proves that the actual measured adder preserves
the first operand, adds into the second modulo `2^n`, and returns every in-band carry
to zero. Its assumptions include fresh physical release records. The source guard
requires `n >= 2`, separation of records from the three data rails, and enough space
for all `n - 1` records. Those are derived inside the proof at every binder assignment.

The fixed-operand contract permits arbitrary caller matrices and spectators. It does
not establish relative phases between different operand assignments. The full
Gidney2025 outcome, the surrounding `gLoop1` invariant and complete recursive
contract consumption remain open.

The final direct source contract passes in `g25-add-no-carry-check-3.log`, including
arbitrary array environments. The generalized existing lowering passes separately in
`g25-adder-array-lowering-check-2.log`. The fresh-source `Audit.Hoare` aggregate
**passed 4,482 jobs, exit 0**, in `g25-adder-final-aggregate-1.log`, after refreshing
27 source readers. All 17 frozen code/source files match
`g25-adder-validation-inputs.json`; all tracked paper source hashes also match.
The direct checks and aggregate enforce the clean-proof and actual-dependency gates.
The result and exact remaining scope are recorded in `FullChainValidation.json`.
The preceding coherent-lookup checkpoint passed 4,480 jobs in
`g25-coherent-lookup-aggregate-5.log` before this new source row was added.

The fresh checked-parser inventory (`g25-adder-source-survey.json`, exit 0) reports
GE2021 33 reachable gadgets / 0 missing rows, CainXu 50 / 25, and Gidney2025 50 / 22.
Gidney2025 previously had 23 missing rows. These counts measure source presence,
not implementation correctness or whether each parent consumes the child contract.

## Proof path and reuse

1. `QParamSpec/Hoare/BasisSupport.triple_of_basis_support` derives fixed-cell support
   from every admitted basis input, including every spectator assignment. It uses
   the existing Kraus representation of `c_eval`: zero weight outside the required
   output subspace forces each Kraus branch into that subspace. This controls the
   off-diagonal entries and then invokes the existing `triple_of_pair_support`.
   It neither changes the semantics nor infers an exact coherent transformation
   from diagonal basis rows.
2. `HoareAddNoCarry.arithmetic_cells` reuses `measAdder_classical_S_holds`,
   `ncAll_eq_vAll_off_carry`, and the existing low/top carry cleanup lemmas.
   It does not reconstruct the measured-adder circuit or its arithmetic induction.
3. `basis_support` uses `ConstAdders.MxLC_addNoCarry` with the explicit clean record
   band. Every branch in its record mixture satisfies the arithmetic output cells.
4. `cells_contract` applies the shared Kraus support theorem, obtaining the
   canonical universal Hoare triple for those input and output cells.
5. `block` pins the actual source binders, assumes and ensures, interprets their
   writers, derives every arithmetic/layout premise from the source guard, and
   discharges the actual `Block`. `parsed_call_contract` ties that row to the
   actual parsed gadget and its lowering.

The existing `MeasAdderShared.g_addNoCarry_lower` was generalized to accept an
optional array environment. Existing callers retain their syntax and default to the
empty environment. The new source endpoint accepts the caller's array environment.
No duplicate lowering or new circuit semantics was introduced.

## Review findings and changes

| Finding | Resolution or remaining work |
|---|---|
| `gLoop1` calls `gidneyAddNoCarry`, but that reachable gadget had no source spec. | Added the explicit arithmetic row and its universal parsed-call proof. |
| The measured adder's fresh record requirement existed only in a mixture lemma. | Added the zero record band and its separation/fit requirements to `.prog`. |
| A basis proof alone did not justify using the row on arbitrary supported caller states. | Proved and consumed the shared Kraus support adapter. It proves support rather than an exact phase relation. |
| The arithmetic backbone was described as missing even though subsequent files proved it. | Replaced the stale claim in `Semantic/MeasAdderShared.lean` with the current proof ownership. |
| The maintained lowering was restricted to an empty array environment. | Generalized that existing proof; old callers remain compatible. |
| Caller composition must account for `@ shift(dlogBase)` and physical record indices. | The standalone source contract is closed. Its full shifted use and state handoff inside `gLoop1` remain to be proved. |
| A proved parent does not show that every recursive child row is present and consumed. | Keep source-row presence, implementation discharge, and parent consumption as separate inventory dimensions. |

The resource column uses the already proved adder costs: `n - 1` Toffolis and
measurements, `7*(n - 1)` T gates, and `cliffAdd(n) = 14*n - 15` Cliffords.
The current semantic endpoint proves the pre/post row. No additional standalone
resource-column theorem is claimed for this new spec.

The placement boundary needs a reusable proof interface. `QParamSpec.QParamAst.Band.wires`
interprets quantum bands at their written absolute indices; `Ctx` supplies a record
base but no quantum placement offset. Meanwhile the existing adder lowering accepts
an `off` for its data wires while its physical `CB` records remain absolute. A caller
proof must transport those two parts correctly. Simply changing a spec context or
adding the offset to every physical wire would not establish the actual shifted call.
The new standalone contract is deliberately not counted as that transport theorem.

## Remaining work

- Compose the actual shifted adder contract and readout contract with lookup in
  `gLoop1`, proving all input handoffs and the loop invariant.
- Preserve the deferred X-measurement phases for coherent exponent inputs. The
  fixed-operand adder support theorem is insufficient for this stronger task.
- Correct the tail's deferred-record and table-pass selection together, with
  matching resource formulas. The identified issue is in the repository translation;
  it is not evidence of an error in the author's published algorithm.
- Discharge the coherent prime/tail contracts, actual table-family and `ehLogD`
  bindings, gradient QFT implementation, and final success estimate.
- Complete recursive source rows, proofs, and actual contract consumption across
  all three papers. The prior GE2021 and CainXu canonical endpoints remain stronger
  milestones than their incomplete recursive inventories.

All work in this continuation concerns `.prog`, Lean, and review documentation.
The `.qppm` and compiler work remains with its separate owner.
