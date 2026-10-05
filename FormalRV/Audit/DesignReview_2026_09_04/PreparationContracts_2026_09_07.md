# CainXu and Gidney2025 chain continuation, 2026-09-07

The requested full conditional final-outcome chains are **not complete**. This pass
closes CainXu's preparation prefix and its complete IQFT admission guard, and repairs
Gidney2025 interfaces that could not express the required handoffs. Declaring a better
row, checking its parser, or proving a dependency gate is not a proof of the final event.
All work described here concerns `.prog` source semantics. No `.qppm` files were edited.

## CainXu: checked composition and source repairs

`CainXu2026.prog` now gives `cosetPrepFromZero` and `hadamards` coherent, spectator-
preserving amplitude-family contracts. The old basis interfaces did not justify
substitution on the entangled/superposed states required by the program. Circuit bodies,
numeric requirements, outcomes, and resource columns were preserved for these rows.
The existing implementation adapters were migrated to these stronger source rows using
the already proved GE coherent implementations; no new basic semantics was introduced.

`HoarePreparationContracts` transports the actual parsed preparation state rows through
the existing definition, field, and variable-renaming congruence interfaces. CainXu's
`kOff` formal is bound to GE's `k`. Requirement transport is proved separately: equality
of the state columns does not establish equality of the admission guards.

`HoarePreparationRequires.conditions_of_top` derives all three preparation calls'
numeric admission facts from the actual top-level requirement. In particular it
derives layout, finite-coset capacity, the two offsets, inverse arithmetic, and the
Hadamard band's fit; these are not additional caller hypotheses.

`HoarePreparationChain.parsed_prefix_from_top_contracts` starts with the actual
top-level input assertion and `ValidState`, consumes both coset contracts and the
Hadamard contract at their distinct actual contexts, then applies the primitive X
rule. It constructs the coherent state entering modexp. `prefix_lower` binds this
four-statement sequence to the checked source. The composition proof excludes the
coset/Hadamard implementation correctness theorems, and its contract-use checks pass.

`HoareIQFTAdmission.iqft_pre_of_top` derives the **entire** parsed IQFT precondition
under every amplitude instantiation at `anzBase = ancZone`. This includes the
auxiliary workspace and register-width clauses omitted by the earlier six-condition
decoder. `stride_value` evaluates the source definition through the existing evaluator
lemmas. `HoareModExpIQFT.parsed_modexp_iqft` now consumes a guarded IQFT row and derives
its guard, rather than assuming an unguarded triple. The modexp/IQFT amplitude handoff
continues to use the constructed predecessor vector and the shared sequence rule.

Still missing for CainXu:

- Full admission of the actual modexp call, including table and record bounds.
- Reindexing the prepared family into the actual CainXu modexp input, including its
  additional clean ancillary band. The preparation and modexp/IQFT theorems are still
  separate segments; the latter starts at modexp's parsed `assumes`.
- Identification of the arithmetic output with the existing number-theoretic reference,
  then measurement, event transport, cleanup, and the actual final `Pr >= 1/16` row.
- Recursive composition of all internal gadgets; 29 reachable gadgets lack source specs.

## Gidney2025: repaired interfaces, with proof obligations still open

The canonical source now declares `gPrimes` and gives `gApproxModexp` a coherent
arithmetic output. Shared scalar definitions describe `dlogAfter`, prime residues,
accumulated contributions, and the actual record widths. Both rows remain obligations
for their real bodies; they have not been discharged in this pass.

A defect in the earlier contract draft was corrected before promotion: `gApproxModexp`
starts with `scatterBand`, so it cannot preserve an arbitrary already prepared mask.
Its input mask is now zero and its output introduces an independent normalized mask
sum. Input amplitudes depend only on the exponent and spectators. The accumulator
output is `s + approxResidue(P,y)`. The draft was corrected as well to prevent reuse of
the faulty interface. This is an artifact-specification repair, not evidence of a
defect in the published paper.

The `gQftMeasure` row was replaced. Its former computational-basis uniform outcome was
insensitive to all QFT phases; it could not justify use after coherent modexp. Its
omitted `ensures` also made the state row false under the existing semantics. The new
row uses the normalized coherent measurement basis of the actual truncated kickback
loop, parameterized by the intended record word `r`. The input now depends on `r`.
Its output specifies the preserved gradient, clean addend/carry rails, and the measured
data word `wordRev(w,r)`, while the outcome is probability one for record `r`. Used
adder records are omitted from the output assertion, using the existing marginal
semantics. No mixed-state syntax or arbitrary final-probability premise was added.

The scalar `qftReadPhase` follows the actual loop: data bit `w-1-u`, record bit `u`,
and distances `1 <= d < min(g,u+1)`. Its sign was checked in 630 numerical cases for
`w=1..6`, `g=2..6`, all words `r`, by explicitly shifting a negative-phase gradient,
applying H, and projecting onto each predicted outcome. Maximum error was
`1.34e-15`. **This experiment assumes coherent modular addition. It is not a Lean
proof of the measured adder or of the parsed QFT gadget.** The code is
`scripts/validation/check_g25_qft_basis.py`.

The top input now initializes `[0,dim)`, including physical records. Initializing only
`[0,top)` did not supply the fresh-record condition needed for the measurement calls
in the density semantics. `SemanticEnforcement.gTopPre` was updated to the same parse.

`HoareQftAdmission.both_preconditions_of_top` now derives both Fourier-call guards
from the actual top requirement, under every record-word binder. The first call
uses data `(expBase,mx)` and physical record base `top+cb`; the second uses data
`(expBase+mx,my)` and record base `top+cb+mx+(mx-1)*(gradBits-1)`. The proof derives
all data, gradient, and complete record-band bounds, with one physical rebase and
no additional layout hypothesis. It passes `#verify_clean`. This is guard admission,
not a state handoff or proof of the measurement-basis row. `HoareAudit` imports it.

Removed obsolete code: missing-ensures refutations for the repaired QFT row, and
`the_chain_would_refute_the_gadget_rows`, whose premise assumed the entire chain.
The old event-window refutation wrappers and unused helper copies were removed too.
`Semantic/OutcomesChain.lean` now keeps only the actual source-column pins and the
event-window regression: the first nonempty record band lies inside the reader's
window. It no longer contains a theorem claiming to refute the current top outcome.

Still missing for Gidney2025:

- The top requirement does not imply the stronger arithmetic row's complete guards:
  mask non-overflow, prime-array identities, and the loop arithmetic/table laws.
  `ResourceWitnessAdmissible` still witnesses the current top requirement only; it
  must not be reported as evidence for admission of the new arithmetic contracts.
- The parameter `ehLogD` is not tied to the actual arithmetic tables by the current
  top requirement. Table-instance and approximation premises sufficient for the
  claimed bound must be stated in the canonical source and justified. A theorem
  assuming the final good-event probability would not repair this gap.
- The coherent arithmetic and measurement-basis contracts must be consumed at the
  actual parsed calls, with arithmetic caller guards, record rebasing, marginal handoffs,
  and the final outcome derived through the existing CP/measurement rules.
  Both Fourier guards are now derived; their quantum input assertions remain to be
  supplied by the predecessor's output.
- Recursive composition remains open; 24 reachable gadgets lack source specs.

## Verification

- Checked program and spec parsers accept the canonical sources; the fresh inventory
  is `PreparationContractSourceCoverage.json`: GE2021 33/0, CainXu 50/29, Gidney2025
  50/24 (reachable gadgets / missing specs).
- The CainXu prefix and its contract-use/exclusion checks were accepted in
  `cain-admission-prefix-build.log`. That invocation also contained an earlier IQFT
  guard error, subsequently fixed; it is not an aggregate success log.
- The corrected complete IQFT admission proof passes `#verify_clean` in
  `cain-iqft-admission-check.log`.
- Fresh binding and aggregate build: `preparation-contract-aggregate-build.log`.
  It completed successfully with 4,192 jobs.
  Final status and source hashes are recorded separately in
  `PreparationContractValidation.json`; consult that file for the validated snapshot.
- Both Gidney2025 Fourier guards pass the direct kernel check in
  `g25-qft-admission-check.log`. The final aggregate also includes the repaired
  source-column/event-window checks from `Semantic/OutcomesChain.lean`.
- Final integration: `lake build FormalRV.Audit.Hoare
  FormalRV.Audit.Gidney2025.Semantic.OutcomesChain` passed **4,194 jobs**, recorded
  in `preparation-contract-final-build.log`. This supersedes the intermediate
  source-regression error in `g25-source-contract-check.log`; the final log accepts
  all seven regression theorems. Source hashes were rechecked unchanged, and the
  touched tracked files pass `git diff --check`.

Build lesson: Lake does not track source-loader IO. After a `.prog` edit, re-elaborate
its reachable binding modules with `scripts/build/build_hoare.py`, then run the aggregate.
Do not count a successful replay of an old binding as validation of a new source row.

## Additional review findings

- A syntactic dependency check is not semantic composition: an unused row hypothesis,
  an assumed whole-chain implication, or a supplied predecessor/success equation can
  conceal the missing proof. Keep the explicit guarded-row consumers and their
  actual state handoffs visible in the canonical endpoints.
- A missing mixture constructor did not justify leaving the QFT row without a state
  postcondition. Measurement-basis inputs and the existing marginal interpretation
  express useful contracts with the current grammar. The previous comments claiming
  the grammar could express no replacement state row were removed.
- Reuse `ResourceProof.zoneStrideN`; a second numerical definition is unnecessary.
  The new IQFT guard evaluator proves the source value equals that existing quantity.
- `scripts/checks/check_free_ensures_binder.py` describes a syntactic occurrence check as a
  proof of unsatisfiability. Occurrence alone does not imply orthogonal projectors:
  a value such as `r-r` is constant despite mentioning the binder. Treat that script
  as a heuristic warning, not as a semantic refutation. It was not changed in this pass.
- `Shor/ProgramAdapters/Gidney2025/Program/HoareDensity.lean` still defines a separate
  `HTriple` with sequence/consequence/loop rules. Its old comments describe those
  rules as missing infrastructure. The maintained `.prog` proof path already has
  these rules in `QParamSpec/Hoare`; do not grow another chain around the older API.
  This legacy module was identified but not migrated in the current pass.
