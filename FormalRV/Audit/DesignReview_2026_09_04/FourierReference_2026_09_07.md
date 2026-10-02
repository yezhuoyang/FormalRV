# CainXu arithmetic/Fourier handoff continuation

The target remains the canonical `.prog` contracts. Neither requested complete
outcome chain is closed. No `.prog`, `.qppm`, or `.sysprog` was changed in this pass.

## Checked progress

- `CainXu2026/HoareModExpInput.source_clean_background` now handles either input
  or output data expressions and either record-leaf choice. The original input
  theorem keeps its statement and reuses this one tensor/layout proof.
- `HoareModExpOutput` pins the complete parsed ensures tensor, including the extra
  clean ancillary band. Its five recursive definitions agree with GE2021's checked
  evaluator. Sufficient expression fuel is `F + 2*numMults + 5`.
- `HoareArithmeticWords.fold_wordState` applies existing `modexp_fold_words` and
  `modexp_fold_off` to the prepared register representation. It introduces no new
  command semantics or arithmetic recurrence.
- `HoareArithmeticReference.output_density_eq_arithmetic` identifies the entire
  coherent output density with the existing arithmetic family, using the shared
  collision-sum reindexing theorem. Off-diagonal terms are retained.
- `HoareArithmeticAdmission.parsed_output_density_of_top` derives every layout,
  capacity, and source-window condition for that identity from the parsed top guard.
- `HoareFourierReference.parsed_prefix_reference_from_contracts` strengthens the
  actual six-statement prefix to the Fourier arithmetic reference density, modulo
  the explicitly discarded arithmetic records. The proof consumes `hprep`, `hmod`,
  and `hiqft`; the dependency gate rejects bypassing the IQFT row with its
  implementation proof. No intermediate-state equality or success bound is assumed.
- `HoareExpMeasureTransport.semantic_row_transport` pins CainXu's actual measurement
  fields and transports its semantic row to the existing GE measuring-row interface
  on the same command. The Born column and state columns are both retained.
  `guarded_row_transport` also transports the full parsed exponent-binder family
  and its admission guards. This is not yet its consumption by the full program.

## Remaining required work

1. CainXu: consume the guarded `cxExpMeasure` row on the prefix output, derive clean
   record/copy cells, and carry the relevant marginal through final work readout.
2. CainXu: apply the existing `pure_iqft_selected_ge_sixteenth` theorem with its
   table, factorization, period, and budget conditions derived from the canonical
   top requirement; translate its selected event to the parsed outcome column.
3. Gidney2025: prime/table/loop admission, coherent state handoffs, the relation
   between the actual arithmetic tables and `ehLogD`, and the final Born bound
   remain open. Its mask-budget repair and Fourier-call admission remain checked.
4. Recursive child-contract coverage and the goal of closing at least half of the
   actual gadget specs remain unestablished. New representation lemmas are not
   counted as newly closed gadget implementations.

## Review findings

- Multiple owners expose different `cxDefs` constants for the same parsed source.
  Although definitionally identical, rewrite matching can fail across those owners.
  This pass uses the existing congruence interface and explicitly typed equality
  proofs; a later ownership consolidation should retain one public source binding.
- Recursive postcondition evaluation needs fuel growing with `numMults`. A fixed
  small fuel is insufficient for identifying the arithmetic recurrence. The new
  reference endpoint states the sufficient fuel explicitly.
- Layout and family-context helper proofs were private despite being reusable at
  both sides of the same contract. `geometry_family` and `window_value` are now
  exported; their statements and proofs are preserved.
- The checked inventory is source coverage only: GE2021 has 33 reachable gadgets
  and 0 missing specs; CainXu has 50 and 29; Gidney2025 has 50 and 24. Spec presence
  must not be reported as semantic closure or implementation-proof coverage.

## Validation

The arithmetic-reference target passed (4,062 jobs). The Fourier reference endpoint
passed its axiom, contract-use, and dependency checks. The aggregate `Audit.Hoare`
passed (4,208 jobs), including both the semantic measurement-row transport and its
guarded-family extension. See `FourierReferenceValidation.json` for exact boundaries.

Logs: `cain-arithmetic-reference-build.log`, `cain-fourier-file-check.log`,
`cain-measurement-transport-check.log`, `fourier-reference-aggregate-build.log`.
