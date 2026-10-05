# Full-chain continuation — 2026-09-08

## CainXu complete semantic endpoint (latest validated checkpoint)

CainXu's two-pass multiplication and complete parsed `cxModExp` implementation now
supply the source row at the canonical program call. The endpoint
`HoareSemanticDischarge.parsed_program_semantic` proves the actual final semantic
row, including validity, cleanup, and `Pr >= 1/16`, from the authored requirements
and structural context/array bindings. It has no callee-correctness assumption.
The old one-assumed-modexp wrapper was removed; the conditional core is retained
and every top-level row is supplied from its implementation.

**Audit.Hoare passes 4,455 jobs, exit 0**, in `cx-modexp-final-aggregate-1.log`.
All source hashes are unchanged. Detailed proof boundaries and failed/successful
checks are in `ModExpCompletion_2026_09_08.md`. The general multiple-piece lookup
row, complete recursive contracts, and Gidney2025's outcome implementation remain
open. The `cxModExp` discharge covers its canonical program call, not every
standalone context admitted by only the gadget's own guard.

Earlier checkpoints follow.

## Modular exponentiation and readout (previous checkpoint)

GE2021 now has `HoareContractChain.canonical_program_semantic_row_from_proved_contracts`: the actual canonical final semantic row follows from supplied preparation, coherent modular-exponentiation, IQFT and exponent-measurement contracts. Its former arithmetic command/lowering and correctness arguments are removed. The direct proof and dependency gates pass. The theorem retains the parsed top requirements and structural context/array bindings, and final residue readout still enters this endpoint through locality.

`HoareReadoutDischarge.parsed_contract` separately proves the complete source readout contract on all admitted physical states and binder assignments. It derives geometry from the repaired `.prog` guard, ties the proof to the parsed body and lowering, and checks quantum preservation, the classical record equation, and Born probability one together. The input now explicitly names fresh physical record cells; a checked dirty-record counterexample refutes the old row. Shared loop semantics are reused. `readout-discharge-check-4.log` passes, exit 0.

**Audit.Hoare passes 4,430 jobs, exit 0**, in `modexp-readout-aggregate-1.log`. All 24 affected source readers were invalidated across the targeted refresh and aggregate, as recorded in `modexp-readout-source-refresh.json`. Current details, source defects and failed/successful checks are in `ModExpDischarge_2026_09_08.md`.

CainXu coherent modular exponentiation, Gidney2025’s full outcome/deferred-phase chain and complete recursive gadget coverage remain open. The preceding measurement checkpoint below describes the previous source revision.

## Measurement rows and consolidated endpoints (previous checkpoint)

The actual `cxExpMeasure` and `gExpAllMeasure` contracts are now discharged
through the shared measurement-loop proof. The canonical `.prog` rows explicitly
require fresh physical records and bounds for those records. The previous
assumptions admitted dirty records that changed the operation; a checked
counterexample exhibits the failure. Circuit bodies and resource formulas are
unchanged. GE's canonical file and draft both inherit the shared source repair.

The proofs establish universal supported-state pre/post behavior, normalized
validity and the actual recorded-word probability of one, preserving arbitrary
spectators. All numeric geometry comes from the parsed requires. The actual
parsed measurement calls are bound to these semantic rows, and their fresh
inputs follow from the program's existing initial state and caller geometry.

CainXu's `HoareSemanticChain.parsed_program_semantic_with_only_modexp_assumed`
supplies preparation, IQFT and measurement internally. GE2021's
`HoareContractChain.canonical_program_semantic_row_with_only_modexp_assumed`
does the same, also deriving the actual IQFT call lowering. Each retains exactly
one circuit-correctness premise: its coherent modular-exponentiation row.
Structural context/array and modexp-lowering pins remain. The generic conditional
cores still consume every corresponding supplied row and retain their dependency gates.
The old intermediate endpoint wrappers were retired without adding alias chains.

**Audit.Hoare passes all 4,427 jobs, exit 0**, in
`measurement-final-aggregate-2.log`. Both final one-contract-use gates pass.
Two actual source measurement contract families were closed; preparation and IQFT
reuse is not counted again. The verified source hashes and failed/direct build
records are in `MeasurementDischarge_2026_09_08.md` and `FullChainValidation.json`.

Still open: coherent modexp implementation discharge and recursive source-spec
coverage. Final work-register readout still uses its checked locality proof;
its separate universal source row needs fresh-record/bound admission. Gidney2025
retains the previously checked conditional prime chain and release/copy proofs,
but its full outcome chain, deferred-phase repair, coherent tail, table/ehLogD
connection and success estimate remain open. Its source bytes are unchanged in
this continuation. Neither stronger endpoint certifies every recursive gadget spec.

## Two preparation blocks and the tail-window repair (previous checkpoint)

CainXu's `HoarePreparationDischarge.coset_parsed_block` and
`hadamards_parsed_block` prove two additional actual gadget obligations as
universal source-bound Hoare blocks. They reuse the GE2021 preparation proofs,
derive guards from the parsed rows, preserve all spectator wires, and supply
the two coset calls and Hadamard call in the existing preparation chain.

`HoareSemanticChain.parsed_program_semantic_with_preparation_iqft_proved` now
supplies those preparation rows and the existing proved IQFT implementation.
Its remaining correctness premises are the modular-exponentiation row and the
semantic measurement row. The conclusion retains the actual program's valid
output, five cleanup bands, and probability at least 1/16. Its clean-proof,
remaining-contract-use, and implementation-dependency gates all pass.

Gidney2025's two tail copies now use `min(w1,m-j*w1)`, matching the author's
clipped exponent slice. `HoareTailWindow.parsed_copy_channel` proves actual-call
lowering, the complete cascade guard, and coherent channel action at every
window. The source resource formula and its proofs were updated together;
the partial-window witness costs 118 Clifford operations instead of 120.
This repairs a program translation defect; it does not prove the complete tail.

The current G25 source hash is
`5B01933B5370298B9B4C2071FBD1A980DD1F0B0D0A3C9614095C63479E77F4C3`;
CX remains `B856A95CA17E2C9251447EB33C519BF22A2A02F03FD39794873E8D08E967C744`.
**Audit.Hoare passes all 4,425 jobs, exit 0**, in
`tail-preparation-final-aggregate-1.log`. This includes the corrected tail resource
proof, universal preparation blocks, stronger CainXu endpoint, and all dependents.

Details, failed-attempt records, and exact proof reuse are in
`PreparationDischarge_2026_09_08.md` and `TailWindow_2026_09_08.md`.
This continuation closes two gadget obligations; the previous release proof is
not counted again. Full Gidney2025 success and recursive coverage remain open.
The remaining measurement row also needs an explicit fresh physical record band
and record bounds in its source contract; the current body toggles old records.
The conditional endpoint must not be reported as an unconditional success theorem.

## Actual release contract closed (previous checkpoint)

`Gidney2025/HoarePowerProductRelease.parsed_block` now proves the actual parsed
`powerProductRelease` implementation against its newly explicit canonical `.prog`
spec. This is a universal `Block` on caller states satisfying the source input,
with every geometry condition derived from its `requires`; no callee correctness
or state-handoff premise is supplied. It preserves a basis address, clears the
entire computed tree, and explicitly requires fresh physical records. Arbitrary
spectator states and width zero are supported. It does not assert a coherent
address-family row or close the pending lookup-release phases in callers.

**Audit.Hoare passes all 4,422 jobs, exit 0**, in
`pprelease-final-aggregate-3.log`, after the successful source-refresh build.
At this earlier checkpoint the G25 source hash was
`91E1DEEEAB03F6FED95EE56A380CBFE71BB5032D6FE037A3F6932303AA0019D7`;
CX remains `B856A95CA17E2C9251447EB33C519BF22A2A02F03FD39794873E8D08E967C744`.
This continuation closes one actual gadget obligation. The half-gadget target,
recursive implementation closure, and full Gidney2025 outcome remain open.
See `PhaseRelease_2026_09_08.md` for the exact reuse path, validation, and the
remaining deferred-phase translation and source-interface findings.

## Prime-loop pre/post chain closed (conditional, previous checkpoint)

`Gidney2025/HoarePrimeExitHandoff.lean` connects the final loop family to the
actual parsed `gPrimes.ensures`. **Audit.Hoare passes all 4,421 jobs, exit 0**,
in `prime-exit-handoff-final-aggregate.log`. The canonical `.prog` source hashes
remain G25 `94029EB4F2F7CBA03D46B2C8FE6367C030E55B2CE67689914F64C0E349F43DA3`
and CX `B856A95CA17E2C9251447EB33C519BF22A2A02F03FD39794873E8D08E967C744`.

The proof uses source identities with readable names (`parsed_ensures`,
`parent_writer_shape`, `step_writer_shape`), evaluates the actual `dlogAfter`
and `approxResidue` labels, removes the empty final ordinary-record interval,
and derives padding separation from the existing source guard. It reuses the
maintained `basisOf` writer lemmas and `reset_absorbed`; it does not introduce
a circuit interpreter, density semantics, or a supplied frame equation.

`HoarePrimeEntryHandoff.masked_envelope_vector` now serves both the input and
output expansions. The original public input theorem and its signature remain.
Its incremental rebuild passes 3,813 jobs in `prime-envelope-reuse-build.log`.

The checked final theorem, `parsed_parent_block_from_contracts`, lowers the
actual gPrimes call and concludes its own parsed `BlockAt`, using every executed
gOnePrime contract, canonical loop induction, and the proved entry and exit
consequences. This is conditional composition, not closure of those gOnePrime
implementations; it contributes zero to the half-gadget implementation count.

The clean-proof gates, executed-contract-use gate, and dependency gates all pass.
`ensures_of_invariant` consumes the proved final coherent vector equality,
discard-set inclusion, and the maintained reset-absorption theorem. Neither an
exit-state equality nor a frame equation is a caller premise.

Earlier exit checks failed on missing imported lemma dependencies, an abstract
list-membership proof that unfolded too much source syntax, and cast-normalized
natural powers in `omega`. The final proof uses an abstract append-membership
lemma and a direct natural-number inequality; it does not increase the heartbeat
limit. The failed logs are superseded by the successful aggregate, not accepted
because individual gate messages happened to print success.

### Confirmed next interface defect

The author reference `Library/2505.15917/source/assets/gen/detailed_example_code.py`
allocates `loop1_vent` at line 29, updates it through all prime passes and the
final clearing pass, and applies it at lines 93–96. The current `.prog` tail
instead reads the Z-basis dlog-reset record and selects prime-zero's table cube.
This confirms the existing source finding around lines 2042–2064. It is a
translation defect; no author/paper defect follows from it.

The current basis-only tail row does not describe coherent phase preservation.
Moreover, contracts that simply forget pending phase records cannot establish
the actual coherent implementation before those corrections are resolved.
The conditional gPrimes composition theorem does **not** repair this defect or
prove its child contracts. Repair the record/phase path and its source specs
before claiming implementation closure or an end-to-end outcome theorem.

Reusing `CleanApproximationWitness.reset_absorbed` also exposed a dependency
design issue: this basic forget-list consequence currently imports the broader
compilation approximation stack. Those existing Lean dependencies were built
for reuse; no `.qppm` or `.sysprog` source was edited. Moving this shared lemma
to a narrower maintained module would avoid that rebuild cost in future.

## Prime-loop entry closed (previous checkpoint)

`Gidney2025/HoarePrimeEntryHandoff.lean` passes the direct Lean check in
`prime-entry-handoff-check8.log` (exit 0). **The aggregate including this module
passes all 4,260 jobs, exit 0**, in `prime-entry-handoff-aggregate.log`.
The 4,259-job result below precedes this entry theorem.

- `parent_assumes_iff_invariant` identifies the **actual parsed gPrimes assumes**
  predicate with invariant 0. It proves the short mask's zero extension, the
  initial zero dlog, the full coherent vector (including cross terms), and the
  equality of discarded-wire sets. No entry-state or footprint equality is supplied.
- `parsed_loop_from_parent_assumes` then lowers the actual gPrimes call and
  consumes every executed gOnePrime `Block` through the canonical loop theorem
  and `Triple.conseq`. Its postcondition is the explicit invariant at P.
- Clean-proof, source-dependency and contract-use gates pass. No custom axioms,
  replacement semantics or source edits were introduced. This is conditional
  composition; it counts as **zero** newly proved gadget implementations.

At that earlier checkpoint, the **gPrimes ensures exit remained open**. It forgets unused persistent
record padding which the final invariant still retains as zero. The maintained
`CleanApproximationWitness.reset_absorbed` theorem already proves the needed
general reset absorption. The source-specific vector/footprint consequence is
now checked above. The coherent tail and remaining full-program gaps below persist.

Review findings from this check:

1. Direct simplification of two different source-derived `Ket.wires` expressions
   in the discard-set equality exhausted 800,000 heartbeats. Proving filter
   congruence once over abstract lists, then instantiating the membership iff,
   resolves this without increasing the limit or unfolding the parser again.
2. In failed checks 6 and 7, `#verify_clean entry_footprint` printed ACCEPTS with
   an empty axiom list after that declaration failed to enter the kernel.
   The Lean command and dependent gates still failed, so these are **not valid
   build results**. The gate should explicitly check declaration existence before
   interpreting an empty `collectAxioms` result as acceptance. This diagnostic
   weakness is recorded for repair; it has not been fixed in this continuation.

**Previous internal-loop checkpoint:** `Audit.Hoare` passes 4,259 jobs, exit 0, in
`prime-state-handoff-aggregate.log`, after refreshing the canonical source readers.
This includes the persistent-record repair, the complete prime-step precondition,
the accumulator prefix bound, the source-bound coherent input/output step, and the
source-named loop lowering, exact contribution recurrence, both changing data-register
handoffs, and agreement of program/specification record offsets.
The gOnePrime source now omits consumed records from both assertions; its new
record-base guard and source-call-bound canonical retained-state Hoare adapter are checked.
It also carries all unused future record bands as zero; the revised complete
precondition is derived from gPrimes in the fresh 4,258-job source build.
`HoarePrimeStateHandoff` now checks full vector and wire-footprint equality between
adjacent prime rows and composes all P iterations with the canonical Hoare loop rule,
bound to the actual parsed gPrimes call. Connecting that invariant's entry and exit
to the actual gPrimes assertions remains open.
CainXu's conditional top SemanticAt chain remains checked.
Gidney2025's full state/outcome chain and the half-gadget implementation target remain
open. No gadget implementation is counted merely for consuming its conditional row.

## Checked CainXu result

`CainXu2026/HoareSemanticChain.lean` proves
`parsed_program_semantic_from_contracts` for the original, parsed eight-statement
`cxProgC`, bound to `CainXu2026/CainXu2026.prog`.

The conclusion is the shared `SemanticAt` of the actual top specification:
normalized positive output, all five output cleanup bands, and the named
nonzero Ekerå–Håstad event with probability at least 1/16. There is no supplied
final probability, terminal density, whole-program correctness, or state-handoff
premise. The only correctness premises are guarded source-bound callee rows:

- Two coset-preparation calls and the Hadamard call (`hprep`).
- The parsed `cxModExp` prepared row (`hmod`).
- The parsed `cxIQFT` prepared row (`hiqft`).
- The parsed `cxExpMeasure` semantic row (`hmeas`).

The X initialization and final residue readout use existing primitive semantics.
All four row groups pass the contract-use gate. The dependency gate checks the
prefix reference, source-derived probability bound, terminal measurement and
readout, exact original-program lowering, cleanup and physical validity.

**This closes the conditional top-level chain, not every gadget implementation.**
In particular, the parent arithmetic row remains an implementation obligation;
its child calls still need their own canonical proofs. The requested half-gadget
target is not achieved by these assertion, admission, and composition lemmas.

The first successful full semantic module build is recorded in
`cain-semantic-chain-build.log`: 4,117 jobs, exit 0. The final aggregate recheck,
after the Gidney2025 source repair and all new imports, passes **4,235 jobs, exit 0**
in `full-chain-aggregate-build.log`.

## Proof path and review boundaries

1. `HoareSuccessConditions` derives factorization, order, word lengths, and the
   error budget from the actual CainXu top guard. It reuses the GE arithmetic
   lemmas after extracting their narrow clause-level helpers.
2. `HoareSuccessTables` transports exactly the parsed modular-table clause,
   including every bounded index, through the shared expression evaluator.
3. `HoareSuccessBound.fourier_success_of_top` applies the existing analytic
   success theorem to the coherent arithmetic reference. It assumes no success
   probability or circuit-state correspondence.
4. `HoareFullProgramLowering.program_lower_from_prefix` reattaches both terminal
   stages to the actual right-associated eight-statement program. The six-stage
   grouping is used only as a proved intermediate; the final circuit is `cxProgC`.
5. `HoareReadoutEvent` identifies the actual parsed event and its physical record
   window. The quantum-width-to-record-base relation is explicit.
6. `HoareFinalCleanup` evaluates all five source writer leaves, proves scratch
   support from the retained reference, and frames it through both terminal calls.
7. `HoareReferenceValidity` proves normalization using the existing arithmetic
   permutation/injectivity and IQFT isometry lemmas. Trace preservation by forgetting
   transfers normalization to the actual mixed state.
8. `HoareTerminalValidity` proves the two terminal commands well formed from
   source geometry, then reuses `validState_preserved`.
9. `HoareOutcomeChain` and `HoareSemanticChain` combine these facts on one run.

No new circuit semantics, custom axioms, `sorry`, or `native_decide` were used.
The public GE success/table/readout theorems retain their original signatures;
new narrower helpers expose the previously embedded proof arguments.

## Gidney2025 progress and source repair

`HoareContributionBounds` proves, through the actual fuel-indexed definitions,
that each `lookup4Val` is between 0 and 730294. Consequently each `accContrib`
and `approxResidue` satisfies the declared sum budget. `actual_no_wrap_of_top`
therefore removes the formerly assumed contribution inequality. This is an
arithmetic contract fact, not a new gadget implementation proof.

`HoareRecordAdmission` proves that evaluating the source's `cWidthApprox(P)` gives
exactly the arithmetic part of its top `cb` equation, and that the rebased call
fits before `recBase`. Both QFT admissions and preparation admissions remain in
place.

The canonical top guard previously did not mention `Pmod`, `Pm1`, or `pAt`, even
though the arithmetic callees require these arrays to equal the prime table. It
now explicitly requires, for each i < P:

- 2 <= pAt(i), pAt(i)-1 < 2^cl, pAt(i) <= 2^ell;
- Pmod[i] = pAt(i), and Pm1[i] = pAt(i)-1.

The concrete resource/admissibility context previously omitted both prime arrays
from its specification environment, even though the program environment supplied
them. `gCtxTop` now supplies the same arrays. The source witness passes its direct
Lean check against all 50 actual conjuncts, with only standard axioms. The obsolete source-occurrence theorem saying
these arrays were absent has been replaced with the corresponding positive pin.

`HoarePrimeAdmission` now passes its direct Lean check. It derives the numerical
values and widths at every prime iteration, proves the same fields are required
by both arithmetic callees, and rejects a corrupted zero first prime entry.
It derives the previously external global 65171 prime-width bound from the top
guard. `HoarePrimeArithmetic` also passes: all six table entries are prime, their
bases are coprime, and the Fermat clause evaluates to true through the actual
`gpAt`, `pAt`, and `powMod` definitions. All checks allow only standard axioms.

`HoareReductionAdmission.reduction_width_of_top` discharges the complete bounded
width clause for the reduction-to-exponentiation handoff. It follows from
`cl <= W3a*w3`, including at insufficient evaluator fuel; this width property
does not need the stronger arithmetic interpretation of the recurrence.

`Semantic/Loop2Reduction` supplies that stronger interpretation. It uses the
existing `loop2StepNat`, `l2subNat`, and `l2fixNat`, without defining a new
algorithm. The descending-loop invariant tracks the active low word: its bound
shrinks by a factor of two each iteration and its residue modulo `md` is preserved.
The completed loop therefore has low `cl` bits exactly equal to `x0 % md`.
The existing `gPyLoop2_value` connects this result to the parsed recursive
definition, with its evaluator depth explicit.

`HoarePrimeReduction.source_reduction_preserves_prime_power` then proves the
actual source equality between powering with the reduced and original exponents.
It combines this invariant with the checked prime-table Fermat law. The direct
Lean check and dependency gate pass. This closes the reduction part of the
pyLoop2/pyLoop3 compatibility obligation. The later continuation below also
closes the arithmetic interpretation of pyLoop3; its quantum gadget remains open.

These are source guard and arithmetic handoff proofs. They are not counted as
newly closed quantum gadget implementations or as the full Gidney2025 chain.

## Remaining Gidney2025 work

The full Gidney2025 outcome chain is **not closed**. Remaining work includes:

- The pyLoop2/pyLoop3 compatibility, dlogAfter bounds, and tail-zero caller laws
  are now proved. Finish call-context admission through the nested prime-loop body.
- Prove the actual coherent arithmetic/preparation/measurement handoffs, consuming
  the source rows and retaining coherences and clean record bands.
- Connect the fixed demonstration tables to the claimed `ehLogD` instance.
  Merely bounding `ehLogD` does not express this connection.
- State the necessary instance and approximation conditions in the `.prog` and
  prove the CRT, mask, finite-order, and truncated-QFT error estimates that lead
  to the actual final 1/8 row. Do not replace these with a final-probability premise.

The fixed table constants are N=765770679491, a six-prime product, and truncation
shift 20. The source's free P, exponent widths, mask size, Fourier precision and
ehLogD must not be treated as automatically valid parameters for that fixture.
`HoareInstanceCapacity.fixed_product_below_reference_capacity` now proves from
this actual top guard that m >= 4 and the fixed L is strictly smaller than N^m.
The direct Lean check passes with only the standard axioms. Therefore the existing
reference algorithm's sufficient condition L >= N^m cannot merely be appended:
that proposed repair would make the top contract unsatisfiable. This does not prove
the algorithm fails; it rules out that route to instantiating the current fixture.

The local `.prog` proof gap is not evidence of an error in the published paper.

## Validation

The source repair was rebuilt with
`python scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025`,
which forces 23 reachable source-binding modules to reparse before `Audit.Hoare`.
The current log is `prime-array-repair-fresh-build.log`.
The new prime, reduction and capacity modules are imported into `Audit.Hoare`.
Their direct Lean checks are recorded in the `g25-*-check.log` files. The fresh
aggregate first exposed two regressions: the layout pin still peeled 45 rather
than 46 clauses, and the witness proof unfolded the entire definition environment.
The pin is updated; the witness instead uses the existing `pAt_app_value` bridge.
The layout regression and source-witness direct checks pass. The aggregate
recheck passes **4,235 jobs, exit 0** in `full-chain-aggregate-build.log`. The original fresh-source
log retains its two failures for traceability; they are not a successful aggregate
checkpoint. `FullChainValidation.json` records the source hashes, successful
checks, consumed contract groups and the remaining open obligations.

Only canonical `.prog` semantic work is owned here. No `.qppm` or `.sysprog` edits
were made by this continuation; those are another agent's responsibility.

## Prime-loop compatibility checkpoint

The follow-up aggregate passes **4,240 jobs, exit 0**, recorded in
`prime-loop-compatibility-aggregate-build.log`. Both canonical source hashes remain
unchanged. Five new modules are imported through `HoarePrimeLoopCompatibility`:
`HoareLoop3Values`, `HoareLoop3Round`, `HoareLoop3Outer`, `HoareLoop3Power`, and
`HoarePrimeLoopCompatibility`. Their direct checks all pass with standard axioms only.

The inner induction follows processed residue windows; the outer induction follows
processed exponent windows. `pyLoop3_full_power` identifies the actual source
recurrence with modular exponentiation. `compatibility_of_top` derives the entire
quantified pyLoop2/pyLoop3 equality used by both gPrimes and gApproxModexp from
the canonical top guard, including the width conditions. Its dependency gate checks
the prime-admission, modular-power, remainder, and Fermat dependencies.

This closes a caller obligation. It does not count as a quantum gadget implementation,
nor close Gidney2025's full outcome chain. The dlogAfter laws, coherent handoffs,
instance connection and final success estimate remain open at this checkpoint.

## Discrete-log continuation

`HoareDlogTables` checks every literal dg/dh row against its parsed source body,
and proves each value is below its prime's period. `HoareDlogValues` interprets
the EH split and preceding-prime row. `HoareLoop1Lookup` and `HoareLoop1Value`
follow the parsed lookup and window recurrences by induction.

`HoareDlogTelescoping.iteration_telescopes` uses modular arithmetic to show that
an iteration replaces the previous prime's selected sum by the current one.
`HoareDlogAfter.dlogAfter_app_value` applies this invariant to the actual recursive
source expression. Its tail theorem establishes `dlogAfter(P+1,y) = 0` for every y.
`HoareDlogBounds` proves that padding in the last window contributes zero and
derives the actual per-prime bound from the exponent width and table bounds.

`HoareDlogAdmission.dlog_clauses_of_top` discharges both quantified clauses used
by gPrimes and gApproxModexp directly from the canonical top requires. The direct
checks and dependency gates pass, with standard axioms only. The aggregate passes
**4,248 jobs, exit 0**, in `dlog-admission-aggregate-build.log`.

These proofs close both discrete-log caller laws. They add no circuit semantics
and do not count as quantum gadget implementations. The full Gidney2025 outcome
chain still requires coherent state handoffs, the table/instance connection, and
the approximation-to-success estimate.

## Full arithmetic-call admission

`HoareArithmeticAdmission.approx_requires_of_top` now proves the complete parsed
gApproxModexp guard at its actual physical record start, cb = top. The source
scalar clauses are projected from that guard; quantified laws and record comparisons
are then proved separately and assembled back into the entire original requires.
No arithmetic law or output state is a premise. Its dependency gate checks the
compatibility, discrete-log, Fermat, and record-allocation dependencies.

The `approx_pre_of_top` endpoint also accounts for the parsed universal amplitude
binder. The top guard does not depend on the amplitude function, as checked against
the actual source definitions. The final aggregate passes **4,249 jobs, exit 0**, in
`arithmetic-admission-aggregate-build.log`. Both admission endpoints pass the clean
axiom gate; the requires theorem also passes the dependency gate. The last direct
attempt log retains a now-fixed missing fuel-cancellation proof in the amplitude
wrapper; the final aggregate checks its repaired version successfully.

At the arithmetic-admission checkpoint, the canonical gOnePrime row still stated
only scratch cleanup. The next continuation promoted the draft's coherent
dlog/accumulator transition into the canonical source and freshly rebuilt all
source readers (4,249 jobs, exit 0). This makes the intended iteration transition
explicit; it does not prove its implementation or the complete loop composition.

Another source-interface gap is visible at gLoop1 (currently line 685): its output
names the fixed arithmetic function pyLoop1, while its implementation reads the
input Tanf through lookupVal. Its requires has no equation linking those two
functions, nor does the top guard supply a Tanf/Tbar correctness clause. The new
lookup recurrence proof proves what the declared arithmetic function means; it
does not establish that arbitrary supplied ANF tables implement that function.
Repairing these source table contracts and proving the coherent gOnePrime row is required
before recursive gadget closure. This observation is not a proved counterexample
to the published algorithm or a certified failure probability for this program.

## Persistent-record repair and iteration admission

The coherent row exposed an additional composition defect: gOnePrime required a
fresh `recBase .. recTop` interval, omitted it from its output, and every prime
called gLoop3/gUnloop3 with the same recBase. The persistent fixup measurements
in gLoop3Step write there; gUnloop3Step reads them without clearing those records.
`Circ.toBaseCom` writes records by XOR, so a later write cannot be treated as
assignment into zero. This is a defect in this .prog representation; no claim
about a published implementation's failure probability follows from it.

The canonical source now reserves `S = (W3a-2)*W3b + 2` slots per prime and passes
`recBase + i*S` to both the compute and uncompute calls. Its top, gApproxModexp,
and gPrimes guards budget `recBase + P*S <= recTop`. The gOnePrime row requires
zero only in its own interval and retains all other intervals as spectators.
The concrete top witness's dimension/recTop changes from 35007 to 35065 to fit
both prime intervals. Resource.OnePrime's source-body pin follows the changed
arguments; the gate-count formula is unchanged.

`HoarePrimeRecordWidth` has directly checked the exact source cWidthPrimes
evaluation and its nonnegativity. Before the scratch repair,
`HoarePrimeStepAdmission.one_prime_requires_of_primes` and its universal-amplitude
precondition wrapper both passed the clean gate and the complete direct check
(exit 0, `g25-prime-step-before-scratch-repair.log`). The updated file additionally
derives the new persistent-interval guard and proves pairwise interval separation;
those additions now pass the fresh build and clean gates. This removes caller admission
premises, not the coherent state-transition implementation obligation.

`HoareRecordReuse` checks the underlying two-write regression using the existing
measurement and basis-state semantics. Its direct check is recorded separately
in `g25-record-reuse-check.log`.

Remaining before the gPrimes composition theorem: establish the coherent loop
invariant and its finite-family reindexing, match accumulated contribution sums
to the parsed endpoint expression at sufficient evaluator fuel, and discharge
the retained-state frame condition for each parsed iteration. Subsequent tail,
measurement, approximation and success-bound handoffs are still open. No quantum
gadget implementation is counted merely for passing these admission lemmas.

### Deferred phase corrections need a fresh source audit

The canonical comments at gUnloop3HalfB and gUnloop3's tail describe omitted
compute-time phase corrections as unstatable because a consumer cannot read
another unit's measurement band. That explanation is obsolete: the current
Parser.lean checkFile path (around lines 2933-2955) credits delegated bands through
uncoveredReads and transfers read-only consumers' obligations to their callers.
It no longer uses the old firstUnwrittenRead-only rule described in those comments.

The local primary reference, Library/2505.15917/source/assets/gen/detailed_example_code.py
(unloop3, around lines 298-328), consumes both saved compute-time table phases and
the local uncompute phases. The .prog explicitly says it drops some of those
saved contributors. This remains an implementation-faithfulness issue for the
coherent gOnePrime row; basis-only cleanup theorems cannot establish the missing
relative phases. Restore and verify those contributors using the existing record
consumer path before claiming a full coherent gadget implementation. No parser
extension or new quantum semantics has been shown necessary for this repair.

## Coherent prefix admission (checked)

`HoarePrimeAccumulatorBounds` connects every masked prefix to the actual third
sum binder of the canonical gOnePrime input. Its bound follows from the parsed
parent mask budget and the existing source-evaluation contribution bound.

`HoarePrimeCoherentInput` extracts the actual parsed input writer, expands its
three sums using the maintained `Ket.toVec` rules, and collects amplitudes under
the map `(z, y, s) -> (z, y, s + approxResidue(i,y))`. The shared
`sum_collectAmplitude` theorem preserves the complete coherent vector, including
off-diagonal density terms and colliding indices. The checked final lemma applies
the actual guarded callee row to this family using the already derived parent-to-
callee precondition. No new state semantics or final-probability premise is added.

This is not yet the gPrimes loop theorem. The output writer must still be matched
to the next input, including consumed-record frames and evaluator-fuel alignment.
The entire input file and its source-bound contract-use gates pass. The parsed
loop adapter `HoarePrimeLoopLowering.body_lower` also passes: it uses the source's
actual loop body and the existing bounded `toBaseCom_unrollAsc_lt` theorem, with
exactly the fold consumed by `Triple.marginal_range`. The 4,255-job integration
checkpoint includes both files. The same envelope proof now covers the output
writer too. `coherent_step_from_contract` gives the complete input/output density
equality after forgetting precisely the output's omitted wires. The source-named
`parsed_call_lower` additionally cites the checked `gPrimes_defines` binding,
evaluates the actual call argument, and uses the shipped call elaborator.

The record-offset equality and both changing data-label equalities are now checked
in the continuation below. The entire output at index i must still match the input
at i+1 after dealing with old records. The conditional step theorem does not assume
this remaining equality, and it does not yet establish it.

`HoarePrimeResidueValue.resAt_app_value` now identifies the actual parsed residue
label with the existing telescoping discrete-log sum followed by modular powering.
`resAt_stable` proves that extra evaluator fuel beyond the explicit threshold does
not change it. Both reuse the existing `dlogAfter_app_value` and `powMod_app_value`
proofs, have no array-correctness or probability premise, and pass the clean and
dependency gates. This closes the resAt portion of the fuel issue; the nested
lookup4/accContrib/approxResidue equality was completed in the next continuation.
The 4,256-job aggregate was the checkpoint for the resAt module alone.

## Exact prefix and parsed data handoffs (checked)

`HoareContributionValues` evaluates the actual parsed `modInv`, `contribOf`,
`lk4`, `lookup4Val`, `accContrib`, and `approxResidue` definitions. The result is
a finite natural-number sum, proved through the maintained expression evaluator.
The modular-inverse bridge interprets the authored modular power; it does not
silently assume an inverse law. The lookup induction handles the source's bit
test and reduction after each selected contribution. The two outer sums use
the existing `valN_sum`; only executed indices need sufficient evaluator fuel.

`source_prefix_step` proves, at one common depth, the source equality
`approxResidue(i+1,y) = approxResidue(i,y) + accContrib(i,resAt(i,y))`.
`source_prefix_zero` supplies the initial contribution. Explicit finite depth
bounds remove the former fuel-stability assumption. These natural-number functions
are value bridges for the parsed expressions, not replacement circuit semantics.

`HoarePrimePrefixHandoff` extracts both changing labels from their actual strided
bands in the canonical gOnePrime row. It proves that the output accumulator and
discrete-log labels equal the next row's input labels in the collected coherent
contexts. The amplitude family remains arbitrary; this is not a mixture of basis
inputs. The common depth is chosen from P, W1, w1, and w4 and covers every executed
iteration without an extra mathematical assumption on the program parameters.

`HoarePrimeLoopLowering.record_width_eval` checks every natural subtraction in
the program's record-width expression against the specification's integer width.
`step_arguments_eval` derives the actual offset `cb + i*recordWidth`, and
`step_lowering_eq` proves that the parsed loop cell and its evaluated-argument call
lower identically through the existing source binding and call elaborator.

The full `gPrimes` quantum loop theorem remains open. Equal register labels do
not prove equality of complete writer vectors, nor do they justify ignoring old
measurement records. No gadget implementation is counted for these bridges.

### Record-interface issue exposed by the handoff

**Checked follow-up source edit:** the source now takes the second route below
for consumed records. Both gOnePrime assertions omit the old ordinary interval
`[cb-i*cWidthPrimes(1),cb)` and old persistent interval `[recBase,recBase+i*S)`.
The new guard `top <= cb-i*cWidthPrimes(1)` is derived by
`original_record_base_value` and `record_guard_of_primes`.
`coherent_block_step_from_contract` consumes the existing `Block`/`BlockAt`
interface as a triple on retained states, with no pure-input or frame premise.
`parsed_block_step_from_contract` attaches the actual parsed gOnePrime call's
lowering witness to this triple. Its contract-use and source-dependency gates pass.
Fresh-source verification passed in `prime-marginal-record-final-build.log` after
fixing one local let-binder introduction in the adapter. The new source hash is
`41FD6709CE91134AAC11D38FC102072BF0F4FA040A19605BE5EC1ADFD4AFE19B`.
The final source-call-bound adapter is included in the 4,258-job
`prime-marginal-record-bound-build.log` checkpoint.
The discussion below records why this change was needed and what remains.

Before this edit, gOnePrime included old measurement records in its coherent
spectator slices: `[top,cb)` includes earlier ordinary records, and
`[recBase,recBase+i*S)` includes earlier persistent records. Its prepared-row
interface therefore starts those records in the same pure coherent family.
After an actual preceding measurement they can be mixed and correlated with data.
A proof of the next prepared row alone cannot be applied to that physical state.
`Triple.marginal_range` makes the missing frame equality explicit; supplying it
as an unexplained premise would merely rename the gap.

Two sound routes were available: prove the actual circuit avoids old records and combine
that with the existing `ResetFrame` rules, or use source assertions that omit the
already consumed intervals and prove/use their `BlockAt` contracts. The latter
would express the intended boundary directly in `.prog`; it needs a source-derived
original record base (`cb - i*cWidthPrimes(1)`) and its layout guard. Neither route
was implemented at the preceding 4,258-job checkpoint; the follow-up above is
implementing the second route.

The finite family also has to zero the future record intervals when specializing
the generic gOnePrime spectator variable to the gPrimes input. Reusing its raw z
index leaves future record bits arbitrary, whereas gPrimes requires them clean.
An amplitude reindexing or an exact writer consequence is required. Merely joining
the accumulator and discrete-log equations does not discharge that obligation.

### Future-record interface and complete iteration handoff (checked)

The actual caller initializes all future private records to zero. The canonical
gOnePrime interface now carries that fact directly: its ordinary zero interval is
`[cb,cb+cWidthPrimes(P-i))` on input and
`[cb+cWidthPrimes(1),cb+cWidthPrimes(P-i))` on output, preserving spectators
only after the whole prime allocation. The analogous persistent intervals are
`[recBase+i*S,recTop)` and `[recBase+(i+1)*S,recTop)`. Its stronger allocation guard
follows from the parent's existing budget. The fresh source build has checked
`remaining_record_end_value`, the revised record guard, and the complete
`one_prime_pre_of_primes`. The aggregate passed 4,258 jobs, exit 0, in
`prime-future-record-source-build.log`. This specializes a private-record
contract to the only caller; it adds no circuit or grammar construct.

`HoarePrimeStateHandoff.lean` proves the full-writer, vector and wire-footprint
joins and a canonical `Triple.range` composition, including a source-bound
gPrimes lowering adapter. Direct verification passed in
`prime-state-handoff-check4.log`; the complete aggregate passed 4,259 jobs in
`prime-state-handoff-aggregate.log`. All clean-proof, contract-use and source
dependency gates pass. The loop's initial/final predicates must still be
connected to the actual gPrimes assumes/ensures. At the final index P, the proof uses
the explicit reindexed finite-family vector as the invariant: the final accumulator
need not fit the gOnePrime input binder's reserved-next-contribution bound. Do not
assume `prefixKey P` lies in that binder or instantiate a nonexecuted gadget row.

The new checked declarations are:

- `term_record_width` and `term_record_endpoints`: evaluate the actual source
  record expressions in each finite-family term's context, with all casts and
  subtraction guards justified.
- `output_basis_eq_next_input`: equality of the complete source writer on every
  ambient basis assignment. It consumes the previous accumulator and dlog label
  equalities and the source record-endpoint values.
- `output_vector_eq_next_input`: the corresponding actual `Ket.toVec` equality,
  reusing `toVec_of_isBasis`.
- `output_wires_eq_next_input` and `output_footprint_eq_next_input`: equality of
  the writer and entire binder-envelope footprints. This is independently
  necessary: basis-vector equality alone cannot identify the discarded wires.
- `loop_from_contracts`: one invariant and `Triple.range` over all P steps. Every
  executed gOnePrime Block contract is consumed; there is no supplied state join,
  marginal-frame equality, final state, or final probability premise.
- `parsed_loop_from_contracts`: the same theorem for successful lowering of the
  actual parsed gPrimes call, using `HoarePrimeLoopLowering.parsed_call_lower`.

Next work is specifically the loop entry and exit, not another per-step equation.
At entry, the parent mask's short strided band plus zero extension must equal the
step's full accumulator band, and dlogAfter(0,y) and the zero prefix must be used.
At exit, the data labels are already correct; the parent output also forgets unused
persistent-record padding that the invariant still fixes to zero. Prove the
corresponding consequence through the existing reset/marginal machinery. Do not
add either boundary equality as a hypothesis to a purported gPrimes proof.

The initial local failures were normalization failures: `Option.getD_some` was
needed to expose the parsed writer, the shifted spectator label needed its endpoint
rewrite before general arithmetic simplification, and the source evaluator's
finite-range monad needed list normalization. Factoring the envelope footprint
lemma removed an expensive failed congruence search. These failures are fixed;
no error-produced proof holes appear in the checked declarations.

## Design findings exposed by this continuation

- Semantic admission currently imports deep `Resource` modules to access source
  bindings and small number-theoretic helpers. Refreshing one top guard consequently
  recompiles unrelated cost and cross-paper semantic modules. Source-binding and
  value-lemma owners should be separated from cost theorem aggregates while keeping
  declaration names stable.
- The old status registers accumulated several conflicting "Current" headings.
  They now have one authoritative opening status and explicitly mark the remainder
  as historical checkpoints. Implementation closure and conditional chain closure
  must remain distinct.
- The proof interface carries evaluator fuel. Expressions such as F+1+2*n+5 and
  F+2*n+6 require a proved arithmetic rewrite before applying a source contract;
  letting elaboration search for this equality caused an expensive failed check.
- Final cleanup requires all five source tensor leaves. Checking only exponent
  reset would miss the additional ancilla, address, accumulator, and adder bands.
- A source guard mentioning no prime arrays cannot imply their correctness.
  Merely showing that a program-side resource fixture has correct arrays did not
  repair the missing specification-side assumptions or context entries.

## Complete CainXu lookup composition

`HoareLookupChain.parsed_single_piece_channel` supplies the complete parsed
`cxLaRunwayAt` channel using the maintained QROM, canonical QCLA Block, and
explicit-record deferred unlookup/release proofs. It preserves coherence and
restores the non-accumulator workspace, with the full record mixture retained.
The direct check and its dependency gates pass. The missing source row is now
explicit in `CainXu2026.prog`; its general `SemanticAt` wrapper, multiple-piece
case and the surrounding multiplication/modexp loops remain open. The top still
assumes `cxModExp`; G25 full outcomes and recursive implementation closure are
unchanged. Source coverage is GE 0 / CX 28 / G25 23 missing rows. Details and
validation are in `LookupComposition_2026_09_08.md` and `FullChainValidation.json`.


The complete parsed `cxLaAt` address-copy sandwich and `cxMultiplyAdd` pass are now
proved as well. The pass invokes the existing measured range rule with the explicit
QCLA scratch band, preserving earlier records and their exact normalization. Its
source parity, table offsets and record stride are checked; it takes no cell-correctness
assumption. Two-pass multiplication, outer modexp composition and the final parsed row
discharge remain open. The aggregate passes **4,448 jobs, exit 0**, in
`cx-lookup-final-aggregate-3.log`. These circuit channels are not counted as three new
universal standalone source-row proofs.
