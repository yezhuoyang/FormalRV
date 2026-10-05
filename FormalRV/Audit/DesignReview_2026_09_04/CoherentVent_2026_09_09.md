# Gidney2025 coherent vent contract — 2026-09-09

This checkpoint predates the reverse-loop record repair. See
[the current record-source notes](Unloop3RecordSource_2026_09_09.md) for its proof
and current validation. The 4,505-job aggregate below is historical; the coherent
vent leaf remains proved.

The canonical `Gidney2025.prog` now states a phase-sensitive `ventCorrectAt`
contract. Its universal Hoare contract, parsed caller cancellation theorem and
normalized identity regression are proved. **Fresh-source `Audit.Hoare` passed
4,505 jobs, exit 0**, after refreshing 27 source readers. All 52 frozen
code/source hashes match.

## Defect and source repair

The previous row quantified over separate basis words `mr` and `y`. Its output
multiplied the target ket by `(-1)^popCountBelow(width, bitAnd(width, mr, y))`.
That is a unit global scalar on each instantiated basis state and disappears
from its density matrix. A basis-state proof therefore did not certify the
relative phases needed by the coherent caller. This is a defect in the audit's
specification interface; it does not by itself establish a defect in the paper.

The existing row now quantifies over a bounded record word and an arbitrary
amplitude family. Both assertions explicitly name the physical record band and
the target band. The output applies the declared sign to each target amplitude.
The unchanged numeric guard requires positive strides, in-range cells and
disjoint record/target bands. The physical record word replaces the previous
classical side column, matching the physical-record convention already used by
the maintained measurement contracts. The circuit body, resource expression,
language and basic semantics are unchanged.

## Canonical proof path

`Semantic/VentCorrect.lean` binds the actual parsed row and gadget. `HoareVent`
identifies its command with the maintained `CircPairRail.ventCorrectAt_pair`
fold. That existing theorem supplies every off-diagonal matrix entry. Fixed
physical records make the coefficient equal to the product of the two source
vector signs. Finite-family linearity then proves the exact parsed density
transformation, including all cross terms.

The shared `PreparedAt.block_of_avoids` rule lifts this to arbitrary caller
matrices and untouched spectators. Layout is extracted from the parsed
`requires`; `ComOK` establishes physical validity. The endpoint quantifies over
every actual source binder and binds both `Block` and `SemanticAt` to the actual
lowered gadget. The lowering accepts arbitrary array environments, retaining the caller's tables.

`HoareVentCancellation.cancel` instantiates the source amplitude with its own
deferred sign, proves the two signs cancel, and uses `Triple.conseq` with the
proved source `BlockAt`. It transforms the actual source postcondition back to
the actual source precondition. Its dependency gate checks consumption of this
source contract and excludes the old basis-only `vcChain_pure` route.

`VentContractRegression` uses target amplitudes `3/5` and `4/5` and record word
one. The input has unit norm. The required correction changes the sign of a
nonzero off-diagonal density entry; the identity command must fail this row.
The kernel checks physical validity, source admission and this identity counterexample.

## Cleanup and review findings

- Replaced the two current chain guides with concise status pages. Earlier
  proposals and contradictory dated "current" claims are preserved in separate
  history files, linked from those pages.

- Removed the obsolete basis-only prepared source proof and its parsed wrapper.
- Removed the old scalar-unit phase adapter and the target-only assertion tests
  tied to the replaced row. The maintained vector/sign and circuit lemmas remain.
- Removed the unused classical record-band declaration.
- Replaced the obsolete aggregate checks with coherent source-contract,
  cancellation and physical-regression gates.
- The former empty-array restriction on lowering was unnecessary: the gadget
  reads no tables. The strengthened lowering keeps the caller's array context.
- The existing semantic and resource modules each bind a `gDefs` environment
  from the same source. Using the maintained phase evaluator requires an
  explicit definitional conversion between those owners. Consolidating those
  source bindings would remove this recurring proof-interface friction; this
  continuation does not undertake that larger import refactor.
- A one-row source change refreshes 27 binding readers and rebuilds substantial
  unrelated resource derivations. In the resumed validation, `Resource.Loop3`
  alone took 383 seconds. This slows proof iteration and makes interruptions
  expensive. A future build/interface refactor should track the exact parsed
  gadget, spec and define dependencies per owner, preserving source-change
  detection and the existing source-binding gates.
- `Gidney2025/FullSemanticCorrectness.lean` has a misleading filename and opening
  headline: its own later caveat says the `.prog` outcome is unproved, and
  `gidney2025_factors_N` takes `hMeasuredOutcomesRow` as a hypothesis. A successful
  build of that module is not an implementation discharge. A name such as
  `ConditionalFactoringBridge` and an opening statement of the remaining
  hypothesis would make that boundary easier to review. The conditional theorem
  itself is not being counted as a closed Gidney2025 outcome here.

## Remaining boundaries

This upgrades one existing source contract; it adds no missing gadget row.
Cancellation is proved for a definite physical record word and an arbitrary
coherent target family. It does not establish coherence between different
record words, nor the handoff from every recursive caller. Measured record
mixtures and their target correlations still need explicit caller proofs.
In particular, the source has one `ventCorrectAt` call in `gUnloop3Round`;
the parsed cancellation endpoint is a reusable contract application, not a
proof that `gUnloop3HalfA` establishes its required correlated input there.
That call currently selects the last inner comparison-release band. The
existing source review identifies the intended control as the matching
`gLoop3` outer trip's helper X-readout. Proving a correct leaf for every record
address does not repair this caller's record selection. The next caller proof
must establish record provenance and bounds from `gOnePrime`'s allocation;
an explicit propagated helper-record base would be easier to review than the
long subtraction expression currently proposed in the source comments.
The next handoff should pin `gLoop3`'s actual measurement statement and the
`gOnePrime` allocation, carry that base through `gUnloop3`/`gUnloop3Rounds`,
and prove the matching reverse-trip index and band bounds before applying
`parsed_cancel`. Despite its name, `mxDescending` now iterates upwards and
writes target bit `k` to record `cb+k`; its existing source contract only
states target reset and does not retain the phase/record relation needed here.

The complete basis-writer `gLoop1` invariant remains proved. Its separate operand
binders do not certify coherent phases across different operands. Gidney2025's
coherent prime/tail implementation, correct deferred-record and phase-table
selection, Fourier measurement, instance/`ehLogD` connection and final success
bound remain open. In particular, the documented tail uses dlog Z-readout
records where the accumulated X-readout masks are needed, and prime-zero table
data where the accumulated prime contributions are needed. This continuation
does not repair that tail.

The current `tailAfterPrimes` row also quantifies over separate basis `y/x0`
words. Preserving its basis exponent word would not certify cancellation of
relative exponent phases. A repaired coherent endpoint must carry the actual
deferred record/target correlations through the intervening measured calls;
discarding those correlations and later proving a phase-sensitive vent in
isolation is insufficient. The new regression prevents that mistake at this
vent leaf, while the parent contracts still need the corresponding repair.

Complete recursive source coverage, implementation discharge and actual caller
consumption remain open across the three papers. GE2021 and CainXu's existing
canonical endpoints remain subject to their documented source assumptions.
No `.qppm`, `.sysprog`, compiler or basic semantics file is edited here.

## Validation

`python scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025`
refreshed 27 source-binding modules. Two preceding processes ended without
completion results; their logs are preserved. All frozen hashes matched before
each resume with `lake --no-cache build FormalRV.Audit.Hoare`.
The resumed aggregate passed 4,505 jobs. The aggregate
log is `g25-coherent-vent-aggregate-3.log` at the repository root. All 52 entries in
`g25-coherent-vent-validation-inputs.json` still match. The finite validator
completed at `2026-09-09T20:43:33.3858593-07:00` with exit 0.

The fresh checked-parser inventory in `g25-coherent-vent-source-survey.json` reports
GE2021 33/0, CainXu 50/25 and Gidney2025 50/22 (reachable gadgets / missing
source rows). This is source coverage, not semantic discharge or caller use.
Axiom and dependency gates pass; no custom axiom or sorry is introduced.
