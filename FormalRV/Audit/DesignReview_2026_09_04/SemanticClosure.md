# Semantic closure pass

This pass follows the request to close the gaps between parsed gadget specifications and
program outcomes. It preserves the language and the existing `BaseCom.c_eval` semantics.
None of the three final Shor success claims is proved in this pass.

## Findings that affect correctness

1. **Cleanup is not modular arithmetic.** The existing modular-exponentiation rows describe
   cleared scratch registers. They do not specify the coherent function on the arithmetic
   register or its correlations with the exponent. They cannot imply the Fourier distribution.
   In GE, the old modular-exponentiation precondition also initializes an exponent register
   that the actual caller has already put through Hadamards.
2. **Tables are not connected to the advertised arithmetic.** Bounds on `T` entries do not
   identify their modular products. `Tbar` needs a phase-polynomial relation to `T` for
   measured unlookup to preserve coherence. Zero tables satisfy the existing width clauses.
   This is a missing specification, not a reason to assume a complete program-output equation.
3. **GE's segmented lookup contract used the wrong writer.** The command accesses
   `posBase + segStride*(i/segLen) + posStride*(i%segLen)`, but its assertion used a uniformly
   strided band. Those are different for the runway caller. Its old ordering requirement
   `ancBase + d ≤ posBase` also contradicts that caller's layout. Removing the ordering alone
   would leave an incorrect assertion. The repair must change the geometry and the writer.
4. **GE top and intermediate rows omitted inherited size restrictions.** The runway leaf
   needs `gSep ≤ pieceLen` and `0 < W ≤ gSep*pieceCount(bits,gSep)`. Otherwise the declared
   runway band can be narrower than the data or the QROM writes can leave that band.
5. **Basis correctness does not justify a coherent caller.** Off-diagonal density entries
   must survive until an actual measurement distinguishes them. A prepared basis row cannot
   serve as the premise for a superposition-preserving program theorem.
6. **Born nonnegativity was unnecessarily assumed.** It is false for an arbitrary square
   matrix, but follows for a positive state. Every `rowOutputState` is positive by the existing
   pure-state and command positivity theorems. Normalization still needs independent evidence.
7. **The old Cain outcome wrapper does not compose its advertised prefix.** Five preceding
   gadget hypotheses are unused; a final distribution hypothesis supplies the missing result.
   GE's old wrapper similarly assumes body implications, junctions and the final Born bound.
   These wrappers are not end-to-end correctness certificates.
8. **The historical EH bound has a different event.** Inspection of the historical theorem
   signature found a bound on `goodOutcomes` including first word zero, with `0 < d`,
   `1 ≤ ℓ`, `2 ≤ m`, and `d < 2^m`. The source events exclude first word zero. The current
   Gidney source also lacks a table-to-`ehLogD` relation. An abstract exact Fourier theorem
   cannot discharge the approximate source circuit without an approximation error bound.
9. **A measurement record must be distinct and initially clear.** The pair proof needs this
   explicitly. Reusing a measured qubit as its own record can reset the guard before a phase
   correction runs. The new phase-release proof concerns the actual distinct-record sequence.
10. **A cached binding still contained the previous Cain record base.** An exact source pin
    detected `dim + offset` where the current source uses `ctrlWire + 1 + offset`.
    `ProgramProof.lean` had not been reachable from the earlier Hoare build. Its old manual
    rebuild-marker advice has been replaced, and the new program target brings it into the
    automatic source-refresh closure. The final validation reparses all reachable bindings.
11. **The old empty-array lowering interface obstructed real program composition.** Both
    measurement lowering helpers now accept the caller's array environment. Their defaults
    preserve existing callers; the source-specific program suffixes carry the same environment
    used by the arithmetic prefix. No assumption that `T` or `Tbar` is empty is needed.

A historical unlookup note also incorrectly described the current source as accepting
`w = 1`. The existing source already requires `1 < w`. New parsed extraction checks establish
that both power-product halves are positive; the stale note was corrected without changing
that already-correct source restriction.

## Shared proof changes

- `Hoare/Outcomes.lean` derives nonnegative projector reads from positive semidefiniteness,
  using the existing `padBand_trace_sandwich`. It derives positivity of the actual prepared
  command output and removes the `hnn` premise from the prepared good-event-mass rule.
- `Hoare/ExpMeasure.lean` derives record-write, measure/reset and exponent-measurement pair
  actions from existing measurement and gate proofs. `Triple.range` proves the loop with
  explicit record freshness. Its finite-superposition result keeps the double sum and
  removes precisely the cross terms distinguished by measured source bits.
- `Hoare/MeasuredUncompute.lean` exposes the relative phase of the real
  H / record-write / conditional phase-and-X sequence. Its cancellation criterion is a
  condition on the phase gadget, not an assumed final program distribution.
- `Hoare/PairSupport.lean` uses the existing matrix expansion to derive a universal support
  contract from all basis pairs. `Hoare/ExpMeasureSupport.lean` proves source reset and frame
  preservation on arbitrary surrounding states, using the coherent measurement theorem.
- Generic readout definitions and their existing basis proof moved from GE's semantic file
  into `QParamSpec/Basis/Readout.lean`. `Hoare/Readout.lean` supplies coherent loop and frame
  proofs through the same `Triple.range` rule. A duplicated update-self proof was removed.

The phase-cancellation criterion still needs a source-bound proof relating the lookup value and phase
table. Proving the criterion as an abstract cell theorem does not discharge that relation.

## Source-specific endpoints and retired paths

| Target | Established behavior | Explicit limit |
| --- | --- | --- |
| Gidney `HoareOutcomes.mzDescending_prepared_parsedCall` | Actual parsed call, reset assertion and probability-one record assertion on the same prepared output | This is the gadget's Born column, not the program's EH event |
| Gidney `mzDescending_universal_parsedCall` and `mzDescending_local_assertions` | Clean physical records imply source reset for arbitrary surrounding states; parsed assumes/ensures remain explicit | Record cleanliness is an additional physical input premise |
| GE `HoareProgram.suffix_cleanup_and_frame` | Actual requested draft's two final calls, sequential exponent reset and scratch preservation | The arithmetic prefix must supply the needed scratch/record invariant |
| Cain `HoareProgram.measurementSuffix_parsed_cleanup` | Actual two-statement measurement suffix with universal exponent reset | The prefix's coherent arithmetic action is still open |
| Cain `HoareProgram.parsed_program_hoare` | All eight actual lowered stages compose by `Triple.seq`, consuming every intermediate contract | The full list of required stage contracts is not yet instantiated |

The two previous `*_outcomes_via_chain` wrappers were deleted after checking callers.
GE's unused `Junction`, its eight-stage implication fold, and its self-only dependency gate
were also removed. Useful parsed lowering facts, outcome algebra and reader regressions remain.
The new program theorem does not take an assumed final Born bound and call it an outcome proof.

GE's existing `geProgC` declaration moved from `Resource/Program.lean` to
`Resource/Bindings.lean`, beside `geGadgets`, with its fully qualified name unchanged.
The retained semantic outcome audit now imports the bindings without importing the entire
resource-program pricing proof. There is one owner for this checked program binding.
Stale rebuild-marker instructions in the affected modules were replaced with the source-refresh
command; changing a comment is no longer presented as the way to reparse a program.

The old GE `geSeg_correct` transport depended on equality with Lookup's straight-layout
assertions. Those assertions do not describe the actual segmented source. The invalid transport
path was removed; `geSeg_straight_prepared` retains the useful circuit theorem under its explicit
straight-target restriction. The new full segmented-writer contract still needs its denotation
bridge to the existing general QROM channel theorem.

## Validation record

The final combined build passed with 3,940 jobs. It checks `Audit.Hoare`, GE's resource-proof
entry point, the retained Cain and GE outcome audits, and the narrowed GE QROM transport.
All 60 new proof gates accept their declarations with only standard Lean axioms.
`SemanticClosureValidation.json` records the commands, source hashes, gate names and logs.
Historical pass-one and pass-two manifests remain unchanged; their hashes describe those
earlier states. This is a targeted integration build, not a claim that every repository target
or the final Shor success theorem has been proved.

- `python scripts/build/build_hoare.py` refreshed all 42 reachable `.prog` binding modules.
  The first aggregate attempt then caught a line-break error in Cain's final lowering premises.
  The corrected Cain module passed directly with all 12 gates. An intermediate compatibility
  attempt caught the missing `geProgC` import; moving its single declaration into shared
  bindings resolved that dependency. The final normal build passed against the refreshed,
  unchanged `.prog` inputs and rebuilt the relocated binding from current source.
- The final passing log is `hoare-semantic-complete-build.log`. Earlier failed-attempt logs
  are retained as diagnostic evidence, not recorded as successful checks.
- All 11 new Lean modules contain no `sorry`, `admit`, `axiom`, or `native_decide` tokens and
  have lines of at most 100 columns. The scoped `git diff --check` also passed.

- `Hoare/Outcomes.lean`: direct Lean pass; normal Lake build passed (2249 jobs).
- `Hoare/ExpMeasure.lean`: direct Lean pass; normal Lake build passed (3712 jobs), with
  all six dependency gates accepting only standard Lean axioms.
- Gidney `Semantic/MzOutcomes.lean`: custom measurement recursion replaced by the existing
  `ExE.comAsc`, and its invariant proof migrated to `Triple.range`; normal build passed
  (3741 jobs). This is an existing semantic action, not a second measurement interpreter.
- Final Gidney universal measurement endpoints: normal build passed (3752 jobs), including
  all ten new gates.
- Phase release, narrowed QROM transport and shared GE readout consumers: normal build passed
  (3771 jobs). The release proof's three gates include its actual `Circ.toBaseCom` lowering.
- The native OCaml compiler accepts all three canonical programs. GE's `.qppm` was regenerated
  for `segWord` and `segExtent`; an independent subsequent check reports three byte-identical
  artifacts, zero differences and zero refusals. Circuit bodies were not changed in this pass.

## Remaining end-to-end obligations

The proof still needs the intended modular table constructor or a sufficiently precise
coherent arithmetic contract, its implementation by the lookup/add/unlookup chain, and the
success bound for the exact source event with all approximation errors accounted for.
These are mathematical obligations. They must not be hidden as `hborn`, an assumed output
distribution, or a composite-junction hypothesis that already states the desired result.

The next proof work should reuse the owners above in this order:

1. Connect GE's parsed `segWord` assertion to the existing `segChan_run_gen` theorem, using
   `HoareGeometry` for target bounds and injectivity. Do not introduce another QROM semantics.
2. Specify the intended modular meaning of `T` and the phase relation for `Tbar`, then prove
   that the actual lookup/add/unlookup calls preserve the required coherent state.
3. Instantiate the arithmetic and IQFT cutpoints in the program Hoare theorem. Its current
   generic stage hypotheses must be replaced by proved contracts of those actual calls.
4. Prove the probability bound for the source's accepted event, including the exclusion of
   first word zero and any approximation error. Then connect semantic correctness to the
   existing resource proof for that same program and parameter assignment.


## Gidney resource compatibility defect found during the fresh build (2026-09-05)

The normal dependency build exposed a stale source binding in `Resource/Tail.lean`.
`gUnloop3Step_defines` still described the old single embedded add-back block. The
loaded program contains its five operations as separate statements, with only the
conditional adder embedded. The old equality was false and the old resource proof
therefore did not check against the current program.

The replacement `u3StepBody` preserves the source expressions, including the association
of natural-number subtraction and record-slot additions, and is checked against the
loaded gadget. Each new spine statement is priced with the existing resource lemmas.
No circuit, grammar, gate semantics, or resource formula is changed by this repair.

Flattening the block adds four elaboration levels. The conditional comparison is now
statement 14 of 23, where the existing comparison theorem requires 25 levels. A
sufficient total step fuel is therefore 41. The resulting sufficient bounds are Step
41, Half 43, Round 47, Rounds 49, Unloop
51, OnePrime 57, Primes 59, ApproxModexp 62, and whole-program body 64. Internal Tail
lemmas retain their historical fuel expressions with an explicit `4 ≤ f` condition;
public program and concrete cost-witness statements use the corrected concrete bound,
without adding a semantic assumption.

A separate stale call in `gLoop4_elab_cost` already promised sufficient fuel 38 but
instantiated its step theorem with the old offset. It now passes the available four
levels of slack and proves that bound. Three old cost-witness comments also claimed
semantic `requires` admissibility without such proofs; they now state their actual
`SpecCost` scope.

Validation status for this compatibility repair: the corrected source-body equality
and the extracted arithmetic resource ledger passed focused direct kernel checks.
The complete downstream proof is in the normal source-fresh integration build. The separately added
`HoareCopyWindow.lean` has passed all six direct kernel gates; it reuses CNOT involution,
the Hoare unitary frame rule, and existing record-mixture covariance on arbitrary
density matrices, and binds width-one loaded copies in arbitrary array environments.
