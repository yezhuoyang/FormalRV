# Gidney2025: the authored outcome event

The final `gidney2025` outcome remains open. This continuation connects its exact
parsed event to the existing Ekerå–Håstad event, without changing the circuit,
source assertions, or the required `1/8` lower bound. It closes no additional
whole source specification. The reviewed minimum remains Gidney2025 43/52 and
58/152 across the three papers; the exact complete count is still unknown.

## Reused proof components

The existing `Semantic/Readout/Outcomes/OutcomesChain.lean` now supplies:

- `readout_reverse_eq`: the established measured-readout decoder equals the
  existing arithmetic `bitReverseVal`.
- `source_words_value` and `source_event_iff`: the actual parsed `wordRev`
  applications and `ehGoodPair` predicate have their intended mathematical values.
- `analytic_domain_of_requires`: the analytic theorem's width and logarithm
  bounds follow from the actual top-level `requires`.
- `ideal_success_mass_ge_eighth`: the existing ideal EH probability theorem
  instantiated at those parameters. Its distribution is explicitly the analytic
  reference distribution, not an asserted distribution of this program.
- `source_event_width` and `source_outcome_iff`: the exact authored outcome is
  equivalent to a lower bound on the selected diagonal mass of an arbitrary
  actual output density matrix.

The last equivalence selects the reversed words from physical record addresses
`c.recBase + cb + j` and
`c.recBase + cb + mx + (mx-1)*(gradBits-1) + j`. The gap between the words is retained.
The context's record base is added once. The event reader's full-width calculation
and extraction of subwindows use the maintained `BasisReadoutEvent` lemmas.

No alternate interpreter, probability definition, Hoare rule, assertion framework,
or bit decoder was introduced. Existing readout evaluation, bit reversal,
source-event interpretation and EH success proofs are reused. The new facts are
adapters for the existing authored obligation, not additional source obligations.

## Remaining mathematical and source issues

1. The top precondition does not impose the lower loops' arithmetic and vent table
   equations on `Tanf` and `Tbar`. Existing local proofs must not be applied without
   establishing those equations for the caller's tables.
2. `ehLogD` is range-bounded but is not tied to the fixed demonstration instance.
   This missing relation was already recorded in `FullChain_2026_09_08.md`.
3. The actual coherent arithmetic channel remains to be established through
   `gOnePrime` and `gApproxModexp`, retaining measured phases through the reverse
   operations. Existing per-basis proofs and lower-loop proofs remain useful;
   their mandatory citation by every parent is not an acceptance requirement.
4. The actual circuit needs a success estimate covering the fixed CRT instance,
   mask and truncated Fourier readout. An ideal bound of at least `1/8`, followed
   only by a nonzero additive error allowance, does not prove at least `1/8` for
   the implementation. A stronger estimate or direct circuit analysis is needed.

These are gaps in the audited transcription and its proof, not established bugs
in the paper. This continuation does not prove that the source outcome is false.
Do not append the reference condition `N^m <= L`: the existing
`HoareInstanceCapacity.fixed_product_below_reference_capacity` proves that it
contradicts this fixed instance's current guard. Do not replace the missing
analysis with an assumed final probability or an assumed output distribution.

## Validation

The aggregate passed 4,941 jobs with all 6,657 expected axiom-clean checks and no
missing checks or errors. The fresh census scanned 32,389 theorem declarations
and matched 332 source bindings. Its positive-conclusion coverage remains
GE2021 36/36, CainXu2026 64/64 and Gidney2025 50/52; those are not complete-proof
counts. The seven public lemmas and two private helpers account for 19 additional
Lean theorem declarations including generated auxiliary proofs. No old theorem
declaration disappeared from the census.

All 1,536 frozen inputs and three build metadata files were rehashed against the
canonical tree and build snapshot after the census, without drift. This run
checks the aggregate closure and 24 maintained target roots; the prior cleanup
run also checked additional auxiliary roots. Rehashing all 1,720 prior checkpoint
entries found only the intended `OutcomesChain.lean` change. Its existing
declarations and source-binding declarations are preserved.

A fresh direct check of the existing `ResourceWitnessAdmissible.lean` reparsed
the top specification and definitions and proved equality with the constants
used by the outcome lemmas. Evidence is recorded under
`compiler/_scratch/gidney-outcome-20260920`, especially `validation.json`,
`census-validation.json`, `fresh-top-binding.log` and `inputs.json`. The existing
aggregate freezer, axiom-check scanner and census were reused. No `.prog` or
`.qppm` was edited. Lean 4.29.1 ran with `LEAN_NUM_THREADS=2`.
