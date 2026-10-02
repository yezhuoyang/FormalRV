# Semantic proof continuation, 2026-09-06

The current requirement, clarified by the user on 2026-09-06, is semantic correctness
of the Gidney2021, Gidney2025, and CainXu2026 `.prog` files in `Audit`. Their QParamSpec
obligations must be connected to the actual parsed source gadgets. `.qppm` generation
and verification belong to another agent. Earlier entries below include work performed
before that clarification; they are historical progress, not the present scope.
Conditional outcome wrappers do not establish full source correctness. Prior validation
logs certify only their recorded snapshots.

## Source scope correction and current boundary

### CainXu preparation and Gidney2025 interface repairs, 2026-09-07

The latest work is recorded in [PreparationContracts_2026_09_07.md](PreparationContracts_2026_09_07.md).
CainXu's actual preparation prefix consumes all three guarded preparation contracts;
its complete IQFT call guard is now derived from the top source. Gidney2025's canonical
source now contains coherent prime-loop/arithmetic interfaces and a deterministic
coherent measurement-basis QFT row, with explicit gradient and fresh-record inputs.
These interface repairs do not complete either full outcome chain. The earlier
missing-ensures refutations and the wrapper assuming an entire Gidney2025 chain were
removed. Source inventory is now 50/24 for Gidney2025. See the new note's validation
section and JSON for the exact checked snapshot.

### Dependency-first continuation, 2026-09-07

The latest user priority is the conditional final-outcome chain before further gadget
implementation proofs. GE2021's measured endpoint now takes and consumes the three
actual preparation rows as additional hypotheses, with caller guards derived from
the top source. Six of seven top-level gadget call sites are consumed this way;
the final `readout` still uses locality, and recursive gadget composition is open.
CainXu's parsed modexp/IQFT pair now requires both gadget rows and excludes the IQFT
implementation proof. Neither change closes the full CainXu or Gidney2025 outcome.

The old text-based recursive surveys were replaced by the checked source parsers.
They find GE2021 33 reachable gadgets / 0 missing specs, CainXu 50 / 29, and Gidney2025
50 / 25. These are source coverage counts, not proof closure counts. A separate
contract-use gate rejects unused row hypotheses at the maintained composition layers.
See [ContractDependencies_2026_09_07.md](ContractDependencies_2026_09_07.md) for this
checkpoint and the remaining work. The following entries describe earlier checkpoints.

### CainXu/Gidney2025 actual contracts, continued 2026-09-07

The current continuation closes CainXu's coherent `cxIQFT` row and Gidney2025's
`powerProduct` and `maskedPhaseFlips` rows by reusing existing semantic proofs through
the shared definition-congruence interface. CainXu statements 5–6 now compose via
`HoareModExpIQFT.parsed_modexp_iqft`, with only the actual modexp row left as a semantic
hypothesis for this pair. Its input is modexp's prepared assumes, not the top initial state.
The previous claim that definition transport needed new binding machinery was removed.

The integration build passed **3900 jobs** (`paper-contract-integration-build.log`).
See [PaperContracts_2026_09_07.md](PaperContracts_2026_09_07.md) for exact endpoints,
remaining program boundaries, review findings and final aggregate validation. The
canonical Gidney2025 full chain remains open; no three-paper completion is claimed.
All work here targets `.prog` source semantics, with no `.qppm` changes.

### Preparation-contract promotion, resumed 2026-09-07

The later agent left `HoareCoherentPrepRows.lean` and a full duplicate source
`GE2021.draft_coherent_prep.prog` outside the aggregate. A direct check of that
snapshot passed (`coherent-prep-resume-check.log`). The canonical shared `.prog` now
has those two coherent `forall alpha` rows for `cosetPrepFromZero` and `hadamards`.
Their bodies, numeric requirements, outcomes and resource columns are unchanged.
The proof owner now uses the existing canonical row bindings and explicitly pins
agreement with the resource bindings. The canonical row owner and its call endpoints
passed the promotion rebuild. The duplicate draft was removed after checking that its
only remaining differences from the canonical shared source were comments. The old
aggregate logs do not certify this source snapshot. The resumed aggregate passed **4177 jobs**
(`preparation-contract-aggregate-build.log`), including the canonical measured wrapper.

The new shared `PreparedAt.block_of_full_input` rule passed a direct check and its
ordinary build. It promotes a prepared proof to `BlockAt` only when the input is a
coherent ket naming every physical wire. It does not promote a local writer assertion
by assuming the unmentioned spectator state is zero. The canonical preparation owner
now has checked `Block` and actual-call endpoints for both rows.
The obsolete zero-background GE coset and Hadamard spec endpoints were removed; the
existing matrix, gate and lowering lemmas remain. `HoareLeaves` now uses the coherent
Hadamard proof and retains its amplitude binder and source-dimension binding.

`HoarePreparationFamily` passed its direct check and ordinary build (3872 jobs, together
with `HoarePreparationRequires`). It collects an
arbitrary finite coherent family by its whole basis word, proves the parsed input
matches that family whenever the gadget's owned bands are clean, and consumes the
actual guarded source row to obtain the exact parsed output density as a Hoare triple.
Its dependency gates exclude the corresponding implementation-row proofs. No classical
mixture replaces a coherent sum, and no normalization restriction is added to the rows.

`HoarePreparationChain.preparation_from_contracts` now proves statements 1–4 by
`Triple.seq` and `Triple.conseq`: the two source coset contracts preserve the coherent
family through their common scratch registers, the source Hadamard contract preserves
both cosets, and the fourth statement uses the primitive X rule. Its dependency gate
excludes the implementation preparation channel and both implementation row proofs.
The resulting reference vector is obtained by interpreting the parsed output assertions;
the existing matrix lemmas are reused only for that interpretation.

`preparation_from_top` derives every numeric guard from the actual top `requires`,
binds the actual three call contexts, discharges the three already proved source rows,
and invokes that contract composition. All five new chain lemmas and both dependency
gates passed directly (`preparation-contract-chain-check3.log`). The modular-exponentiation
handoff now consumes this triple instead of `parsed_preparation_correct`; its new gate
requires the preparation consumer and forbids the old whole-prefix implementation proof.
The integrated build of both GE outcome chains passed: **4055 jobs**
(`preparation-contract-integration-build.log`). Family and Chain are registered in
`Audit.Hoare`; no complete three-paper claim is made here.

The canonical measurement-contract endpoint is now
`HoareContractChain.canonical_program_semantic_row_from_contracts_measured` (defined in
`HoareContractChainMeasured.lean`). It invokes the measured chain and retains the actual
top binders and declared record origin. Its final lifting and record-origin interpretation
are shared with the older canonical wrapper, not copied. The shared lifting passed
directly (`contract-semantic-lifting-check.log`); the new wrapper and its dependency gate
passed in the aggregate. Its gate requires the measured theorem and forbids falling back to the
non-measured theorem or the implementation-level program theorem.

Current remaining GE correctness hypotheses of that canonical endpoint are exactly the
guarded parsed rows for `gModExpIdealLoaded`, coherent `gIdealIQFT`, and `gExpAllMeasure`
at the specified actual lowered calls. The preparation rows have been proved and consumed.
Existing implementation lemmas for the remaining gadgets still need to be packaged as
those row instances to discharge the hypotheses. The older implementation-level full-source
theorem remains available, but is deliberately excluded from this contract proof path.
The source's single-piece geometry, padding and large-order restrictions remain unchanged;
this does not establish the unrestricted resource claims or classical factor extraction
of the three papers.

Validation provenance: the promotion pass refreshed 19 GE source readers; their affected
consumers were rebuilt normally in the successful 4055-job integration. `Semantic.OutcomesChain`
was rebuilt through its refreshed binding dependency. Before the final aggregate, only the
remaining independent `TableLayout` and `SemanticEnforcement` generated traces were removed
to force fresh reads. All 22 reachable GE readers were therefore refreshed for this source
snapshot. CainXu2026 and Gidney2025 `.prog` hashes equal the previous validated checkpoint.
The final aggregate includes the new preparation owners and canonical measured wrapper;
the source-validation manifest records current hashes and preserves the predecessor manifest.
No `.qppm` file, language definition, or circuit body was changed in this resumption.

Review findings from this resumption:
- Unregistered, checked-looking proof files can be absent from the build checkpoint;
  distinguish their direct validation from aggregate coverage.
- A full duplicate `.prog` used to trial two changed specs is a drift risk; remove it
  after canonical promotion validates instead of maintaining a second proof target.
- The old Hadamard call endpoint only admitted the prepared all-zero background. Its
  replacement must preserve the source amplitude binder and bind `dim` explicitly.
- The prior checkpoint notes contain historical statements that became false later in
  the same file. Read the newest dated sections and the source validation manifest.
- The first promotion build exposed a module doc comment placed before imports in the
  shortened coset lowering owner. It was corrected to a regular leading comment; this
  was a migration syntax error, not a semantic failure.
- `HoareContractChainMeasured` still duplicates much of the non-measured theorem's prefix.
  Its missing universal `SemanticAt` wrapper is now supplied; final lifting is shared.
  The repeated prefix is a remaining interface maintenance issue.
- The conditional chain signatures retain redundant `hTT`/`hTB` compiler-table bindings
  (reported by Lean's unused-variable linter). Actual lowering equalities and gadget-row
  hypotheses already bind the command behavior; these parameters can be removed in a
  coordinated API cleanup. They do not add a hidden success assumption.
- Spec-only edits invalidate a large set of implementation-channel and counterexample
  modules through shared source bindings. The preparation integration rebuilt arithmetic,
  Fourier and terminal proofs whose statements were unchanged. Separate stable parsed
  program/definition bindings from per-row spec bindings where possible, while retaining
  an explicit source-origin agreement check. This is a build-dependency design issue,
  not a reason to skip the source-fresh audit checkpoint.
- The Gidney2025 gap map predates the shared full-input and measuring-row composition
  rules. Its statements that the rail has no such rules are historical limitations, not
  evidence of a remaining fundamental semantic barrier. The specific QFT rows still need
  enough information about coherent inputs: uniform basis probabilities alone do not
  determine interference. No Gidney2025 success theorem follows from the GE2021 work.


### Historical checkpoint: contract chain milestone, 2026-09-07, before preparation integration

The following records the predecessor agent's snapshot. The resumed preparation section
above supersedes its statements about statements 1–4 and the canonical measured wrapper.

**GE2021: a conditional contract-composition theorem now exists.**
`GidneyEkera2021/HoareContractChain.parsed_program_from_contracts` proves, for the actual
parsed `ge2021Ideal` program, the parsed `ensures`, the named `outcomes` bound
`Pr[…] ≥ 1/16`, and `ValidState` of the output, from these premises only: the parsed top
`requires` with the caller's scalar/array/record bindings; the actual lowerings of the two
contract calls (syntactic pins); the parsed, guarded `gModExpIdealLoaded` row for the
lowered statement 5; and the parsed, guarded coherent `gIdealIQFT` row for the lowered
statement 6. `canonical_program_semantic_row_from_contracts` is the same result as the
`SemanticAt` row of the canonical program under its parsed binders and declared record
origin. A dependency gate cites both parsed rows, both derived preconditions and the shared
Hoare rules, and forbids the modexp and IQFT implementation channels, the
implementation-level program theorem, and the implementation-level IQFT row proof.

What the chain does with each statement:

- Statements 1–4 (two coset preparations, exponent Hadamards, `X(ctrl)`): still the existing
  implementation proof inside `HoareModExpPreparationHandoff`. Their parsed rows are
  zero-initialised basis rows without a spectator scope; they cannot be instantiated on the
  intermediate states, so they are not consumed. Strengthening them to `∀α` rows with
  spectator slices is the remaining source work for this prefix.
- Statement 5: the parsed `gModExpIdealLoaded` row is consumed. Its complete parsed
  `requires` is now derived from the top `requires` at the actual call binding `cb = ctrl + 1`
  (`HoareModExpRequires.modexp_pre_of_top`, same fuel on both sides, every conjunct including
  the nested truth-table and phase-table clauses). This closes the "remaining hypothesis" of the
  previous checkpoint.
- Statement 6: `spec gIdealIQFT` was strengthened in `GE2021.shared.prog` to a coherent
  `∀α .` row over `Σ z < 2^dim . Σ e < 2^(numMults*wExp) . α(z + 2^dim*e) * (spectator ⊗
  exponent ⊗ spectator)`, whose `ensures` names every device wire. The basis-input row could
  not fix relative phases between exponent words and was unconsumable inside the coherent
  computation. Its proof was migrated (`Semantic/ChainIdealIQFT.gIdealIQFT_correct`, still from
  the callee's own action lemma) and the chain gate lists were updated. The chain derives its
  `requires` from the top (`HoareIQFTRequires.iqft_pre_of_top`), instantiates its amplitude
  binder at the modexp output family by coherent reindexing (`HoareIQFTFamily`), and evaluates
  its `ensures` (`giqft_post_eq_mat_pre`). The new row parses in all three readers (spec,
  program and definition readers agree with the cached gadget/definition environments).
  ⚠ `GE2021.qppm` still carries the old basis row; regeneration belongs to the `.qppm` owner.
- Statements 7–8 (`gExpAllMeasure`, `readout`): their parsed rows are basis rows with
  `Pr[…] = 1`; a measuring channel's action on a coherent, entangled input is not determined
  by such rows alone. The complete-positivity/locality argument that makes them consumable is
  now formalised generically (`QParamSpec/Hoare/KrausForm`: explicit Kraus lists, the
  Heisenberg dual and its positivity; `QParamSpec/Hoare/MeasuringRow`:
  `record_marginal_of_basis_rows`, `cleanup_of_basis_rows` — on ANY positive input with clean
  measured/record bands, the record marginal equals the input's band reading and the measured
  band is cleared). In the chain theorem recorded here, statements 7–8 still enter through the
  lowering (`HoareSourceTerminalPure`, `HoareTerminalValidity`); the adapter that consumes the
  parsed `gExpAllMeasure` row through `MeasuringRow` is in progress
  (`HoareExpMeasureRow`, see below). Statement 8's row is not needed by the top row at all;
  only its locality and well-formedness are.

The chain invariant after statement 5 is the retained state `forgetRest rs ρ`, where `rs` is
exactly the wires the modexp `ensures` leaves unnamed — proved to be a subset of its fresh
record band (`HoareLoadedModExpNaming`). Every later command is shown to commute with resetting
that band (new shared rules in `QParamSpec/Hoare/ResetFrame` and `ResetFrameCells`:
`ComAvoids`, `c_eval_forgetRest_comm`, `forgetRest_conj_comm`, `bandReadsProb_forgetRest_eq`,
`trace_mul_forgetRest_eq`, `satCells_of_forgetRest`, `satCells_forgetRest`); the event, the
cleanup cells and the trace are blind to it. Positivity of the intermediate states is
unconditional (`c_eval_psd_preserving`), so no `ComOK` of the contract commands is needed.
The final `1/16` bound is proved on the pure reference state at the vector level
(`HoareIQFTPureBound`, gated to avoid every lowering) from the existing error and Fourier
theorems and the top decoders.

Design decisions and defects recorded this session:

- Two bindings of the same source row exist (`ResourceProof.geIQFTReq` in `Resource/Bindings`
  and `SemanticProof.geIQFTReq` in `Semantic/ChainIdealIQFT`); the chain uses the latter, and the
  same holds for `geDefs`. Until the fresh-reader refresh, a stale olean of one binding can
  disagree with the other — a reason to consolidate the bindings later.
- The chain binds the caller environment's surface `cb` to the physical record base
  `ctrl + 1` through `hargs`/`hcb`; the program body never reads its surface `cb`.
- A parenthesis miscount in a multi-line `Σ` ket falls through to the writer parser
  ("writer must start `|`"), which is misleading; the row text was corrected.
- `Resource/Program.olean` was stale against its source at session start (the aggregate
  build had replayed it); a targeted rebuild resynchronised it.
- `HoareModularIQFT.ladders_basis_over` is now duplicated as
  `ChainIdealIQFT.giqft_ladders_over` (the row module cannot import its consumer); the
  downstream copy should become an alias in a later cleanup.
- `HoareIQFTFamily` contains no copies any more: it imports the rebuilt row module.

**Statement 7 from its parsed row.** `HoareContractChainMeasured.parsed_program_from_contracts_measured`
(same namespace, same conclusion) adds one hypothesis — the parsed guarded `gExpAllMeasure`
row as a `SemanticAt` at the call's record context (`HoareExpMeasureRow.measCtx`: `cb` bound
to the physical measurement slot, record base `0`) for the actual lowered statement 7 — and
consumes it through the generic measuring-row theorems. Its gate forbids every lowering law of
the measuring loop and both lowering-based terminal theorems. The proof prefix through the
retained state after statement 6 duplicates the first theorem's text; extracting it is a
cleanup item.

Validation for this milestone: the aggregate fresh-reader build
`hoare-contract-chain-build.log` (4,170 jobs, GE2021 and CainXu2026 readers refreshed) covers
the first chain theorem and the coherent IQFT row; the four modules registered afterwards
(`KrausForm`, `MeasuringRow`, `HoareExpMeasureRow`, `HoareContractChainMeasured`) passed a
targeted `lake build` (4,051 jobs) and are recorded in `SemanticSourceValidation.json`; the
aggregate must be rerun at the next checkpoint. The narrower GE2021-only fresh build
`ge-contract-chain-fresh-build.log` failed only at `Audit/SuccessEventBindings` because the
CainXu2026 reader olean was stale after that source repair; it is superseded.

Gidney2025 and CainXu2026: their contract chains remain open.

CainXu2026 source repair (this session, `CainXu2026/CONTRACT_CHAIN_GAP_MAP.md`): the top
`requires` of `CainXu2026.prog` now carries the GE2021 clauses it lacked (the modular
`T` law, the `Tbar` phase-word law, the large-order guard, the padding budget, the factor
clauses, `N*2^cm ≤ 2^bits`, the single-piece geometry), with new `params g, gInv` and
`amps α`; its outcome bound is `1/16` (the ideal `1/8` less the finite-coset budget), stated
explicitly as not yet proved. `cxModExp` is now a `∀α` exact-recurrence row (the GE2021
`geModState` defines copied and pinned `rfl`-equal; the QCLA runway add is `(x+y)%2^n` per
piece like the Cuccaro adder, so the recurrence is unchanged, with `ancZone` as an extra named
scratch band); `cxIQFT` is the coherent IQFT row verbatim. The previous frame-only `cxIQFT`
row proofs in `HoareIQFT.lean` were removed with that row; pins in `FrameInEnsures`,
`OutcomesChain`, `SuccessEventBindings`, `ShorSucceedsWithBoundedProbability` were updated.
The full chain for Cain still needs the twins of the GE2021 modules (writer evaluation,
requires decoder, prefix handoff at the Cain layout, terminal transport); six spine gadgets
(`cxMultiplication`, `cxMultiplyAdd`, `cxLaAt`, `cxLaRunwayAt`, `cxUnlookup`, `cxPhaseFixup`)
still have no spec block. ⚠ `CainXu2026.qppm` still carries the old rows and `1/8`.

Gidney2025 analysis (this session, `Gidney2025/CONTRACT_CHAIN_GAP_MAP.md`, no source edit):
`gApproxModexp` and `gOnePrime` are cleanup-only basis rows and `gPrimes` — the spine — has no
spec block at all, so no chain can pass statement 2. Proposed `∀α` rows expressing the
accumulator as `s + approxResidue(P, y)` (the truncated CRT sum built from the existing
`contribOf`/`Mtrunc`/`pAt`/`gpAt` defines) parse in all readers on the draft file
`Gidney2025.draft_contracts.prog`. The modulus, base and its inverse are hard-coded
instance literals in the current source, so Assumption 1 (modular deviation), the CRT size
condition and the order guard need new parameters and six additional top `requires` clauses
(listed in the map) before `≥ 1/8` is provable at all; Assumption 2 and the Coppersmith step can
only be Lean hypotheses. The two `gQftMeasure` readouts' state row is refutable and their Born
value is not expressible in `SExpr`; these are recorded, not repaired.


The user's immediate milestone is a conditional theorem for each of the three
programs: its actual parsed gadget contracts imply the actual final semantic
outcome. Unproved gadget implementations may remain explicit row hypotheses;
unproved handoffs, loop invariants, or the program's own outcome may not be hidden
as additional correctness hypotheses. **This milestone is not yet complete for
any of the three programs.** The proved GE2021 implementation theorem below does
not establish substitutability of gadgets using their written rows alone.

The shared `Hoare/MarginalComposition` now supplies canonical sequence/loop
interfaces using the existing `forgetRest` semantics. Review finding: the older
`seqBlind` full-output equality is too strong for commands that preserve old
measurement records. Such a command need only have the same retained output
after old records are forgotten. The new rule states precisely that condition;
concrete call footprints must still discharge it. No new state, command, or
event semantics were introduced.

`Hoare/CoherentReindex` encodes a finite caller family into a source amplitude
binder. Colliding indices add amplitudes before forming the density matrix, so
off-diagonal interference is retained. `HoareLoadedModExpContractUse` actually
consumes the parsed `geModExpReq` hypothesis for an arbitrary command. It does
not call the arithmetic command's implementation correctness theorem. These
helpers passed the ordinary 3,861-job build recorded in
`modexp-contract-use-build.log`. Its retained-state frame and caller-admission
premises are not yet a complete program chain.

Additional interface defects confirmed directly in source: GE2021's IQFT row
specifies basis inputs only; Cain's `cxModExp` and `cxIQFT` rows constrain scratch
cleanup but omit the arithmetic/Fourier output needed for success; Gidney2025's
`gApproxModexp` row likewise omits its computational result and error budget.
These rows require substantive strengthening. Merely proving the current rows
cannot supply the missing information. Cain's older `ComposeFromGadgets`
comment also incorrectly treated a failed literal assertion equality as proof
that composition was impossible; that comment has been corrected. Implication
and framing, not literal equality, govern the general Hoare handoff.

The helper build above is historical. The current ordinary aggregate passes
4,083 jobs in `hoare-contract-layout-build.log`, including the concrete handoff
and source-derived layout described next.

`HoareModExpPreparationHandoff.parsed_prefix_from_contract` now checks the actual
first five GE2021 statements. It proves both coset seeds fit the parsed four-sum
input, identifies the complete coherent prepared density with that input, and
uses `Triple.seq` to consume the guarded `geModExpReq` row for statement five.
The actual call lowering and all evaluated call arguments are retained,
including `cb = ctrl + 1`. The caller environment's unrelated surface `cb` is
not equated to this rebased physical record position. Preparation side
conditions are decoded from the authored top requirement.

The maintained dependency gate requires the parsed row bridge, the concrete
input interpretation, and `Triple.seq`, and forbids `parsed_modexp_channel`,
`parsed_arithmetic_prefix_channel`, and `post_of_channel`. The original five
clean gates and this dependency gate passed the direct check in
`modexp-preparation-handoff-check5.log`. The current six clean gates, including
`layout_from_top`, and the dependency gate also pass the ordinary aggregate
in `hoare-contract-layout-build.log`. This demonstrates use of the row for
the arithmetic transition; the first four preparation steps still reuse their
existing implementation proof. The supported tensor layout is now derived from
the actual top requirement through the existing arithmetic/success decoders;
it is no longer a hypothesis of `parsed_prefix_from_contract`.
**Remaining premises:** the arithmetic row and its parsed numeric admissibility,
alongside explicit caller parameter bindings and the actual call lowering. The final
outcome is not a premise or a conclusion of this prefix theorem. This is one
concrete handoff, not the requested complete three-paper contract chain.

Proof-engineering note: generic `split_ifs` on the large interpreted tensor
exceeded simplification limits. The maintained proof reuses the existing
per-band interpretation lemmas and separates data, padding, exponent, and
spectator cases explicitly. The failed check/build logs are retained as
diagnostics and are not successful validation records.

### Review path for the GE2021 source theorem

Review source association first in `HoareBindings`: it owns the draft parse and
its equalities to the canonical program, gadget environment, definition
environment, and complete top spec. `HoarePreparationRequires`,
`HoareArithmeticRequires`, `HoareSuccessRequires`, and `HoareFinalCleanupRequires`
decode numeric facts from that actual source requirement. Their structures are
proved consequences, not caller-supplied replacement contracts.

`HoareSourceState` identifies the actual first five calls followed by IQFT with
the computed coherent vector and its normalized old-record mixture.
`HoareSourceSuccessRequires` proves the selected exponent event on that same
run. `HoareSourceTerminal` transports it into the actual source record event;
`HoareSourceCleanup` proves the actual source postcondition after those same
last two calls. `HoareSourceValidity` is the normalization bridge, not a new
definition of physical state.

`HoareSourceCorrectness` assembles the actual eight statements using these
endpoints. `HoareSourceSemantic` is the checked public `SemanticAt` wrapper for
the canonical parse, extending the zero-input result to every valid state
satisfying the parsed input assertion. Both pass ordinary build 3949. A source
circuit theorem does not automatically
certify every independently stated intermediate gadget row; the loaded-state
row adapter remains explicitly tracked below.

### Latest validated source snapshot

**Ordinary aggregate build: PASS, 4,083 jobs**
(`hoare-contract-layout-build.log`). This adds the shared coherent reindexing and
retained-state rules, the guarded contract-use bridge, and the concrete GE2021
preparation handoff with its layout derived from the top row. The preceding
4,079-job aggregate (`hoare-source-caller-writers-build.log`) includes Cain's contiguous coherent
adder caller and the twenty-one-gate GE outer writer adapter. The preceding
4,077-job build (`hoare-source-witness-cain-build.log`) checked the complete public
GE2021 row, its concrete input, the strengthened Gidney2025 vent row, and Cain's
coherent in-place QCLA channel. The 4,074-job aggregate also checked the generic
finite-family writer extraction, its unchanged loaded-cell caller API, and the
legacy source-shape cleanup. All twenty-one GE source-reader modules reachable
from the audit have been deliberately refreshed across these integration batches.
The five selected `.prog` files were unchanged during the final batch. Selected
source/proof hashes and precise proof limits are recorded in
`SemanticSourceValidation.json`; earlier manifests remain dated snapshots.

The public GE2021 endpoint is now `canonical_program_semantic_row`, retaining
`geTopReq.binders` through the existing `underBinders` interpreter. It consumes
the existing nil-binder source pin and derives the physical record origin from
the actual parsed `qWidth` expression and its evaluation. The per-context
`canonical_program_semantic` helper remains available. The concrete
`canonical_437_nonvacuous` result advertises the quantified row and checks both
the numeric and physical input domains. These strengthened interfaces pass the
ordinary aggregate, not just a detached direct check.

The repaired canonical GE2021 program's complete parsed **semantic** contract is
proved. Gidney2025 and CainXu2026 full program outcomes remain open. The GE2021
result is the authored nonzero EH good-pair event under the explicit source
requirements; it is not an additional classical factor-extraction or physical
compilation claim. Closure of every intermediate gadget contract is separate.

The supported regime is explicit: `gSep = bits` and `pieceLen = bits` (one
piece), the stated large-order guard, constructive truth/phase tables, and the
finite-coset padding budget. This is correctness of the repaired repository
encoding and contract, not a proof of every parameter regime in the published
GE2021 construction or evidence that the publication itself is false.

The source program theorem uses exact channel laws for its actual parsed bodies.
It must not be restated as a theorem that arbitrary replacements satisfying the
older basis-only gadget rows preserve the final outcome. Such rows can lose
relative-phase information needed by coherent callers. The full amplitude-family
loaded-state row and coherent Cain QCLA caller adapters address that interface
gap. The Gidney2025 vent basis row is now fully proved as written, while its
independent vector-phase theorem remains necessary for coherent phase reasoning.

`HoareSourceWitness` passes thirteen clean gates and provides a concrete
application at N=437: the actual canonical program lowers at fuel 47 and physical
dimension 5853, and satisfies the complete quantified semantic row at specification fuel 64. It reuses
`TableContractRegression`'s checked tables and requires proof. It also proves a
normalized positive input satisfying the actual source assumes, so neither the
numeric nor physical input domain is empty. Ordinary integration passed in the
4,077-job aggregate above.

Gidney2025 `HoareVent` and its `HoareAudit` adapter now pass ordinary build 3971,
including the complete parsed quantified row and classical record preservation.

Aggregate source coverage was completed without reusing stale GE readers:
the first fresh batch rebuilt eighteen source readers; the aggregate run refreshed
the remaining `HoareLeaves`, `SemanticEnforcement`, and `TableLayout` readers.
Only success-status comments changed in `.prog` after the eighteen-reader refresh.

The canonical `HoareSourceSemantic.canonical_program_semantic` and full
`HoareSourceCorrectness` now pass ordinary build 3949
(`ge-source-semantic-build.log`). The result uses the shared `SemanticAt`
interface on every physical input satisfying the actual source assumption,
preserves physical validity, and proves both actual ensures and actual outcomes.
Its statement is bound to the canonical parsed program and gadget environment.
The source comment claiming the finite-coset and distribution proofs are still
missing was updated; no language, body, or specification expression changed in
that documentation update.

Aggregate inspection found two obsolete `rfl` theorems in `SemanticEnforcement`
that still asserted the *old defect*: an accumulator-free GE2021 postcondition.
Those claims and their duplicate parser binding were removed, with no callers.
Their replacement positive coverage is the existing actual-expression/action
gates in `HoareLoadedStateSource` and `HoareLoadedStateAction`. The useful
quantum-only skip counterexamples and parsed nonzero-event controls remain.
The file's misleading historical introduction was updated. Aggregate validation
of this cleanup passed in the 4,074-job build.

Cain's `HoarePieceAddCoh` additionally passes four direct clean gates. Its actual
parsed `qclaPieceAddC` caller derives the complete `qclaInPlace` requirements from
its own requirements, splits the scratch precondition internally, and proves the
exact coherent accumulator update. The addend, its spare carry, and arbitrary
spectators are preserved. This is a channel theorem over the parsed body; a
complete Cain program outcome theorem is still outstanding. Ordinary integration
of this last caller passed in the 4,079-job aggregate.

`HoareLoadedModExpWriters` passes twenty-one direct clean gates. It interprets the
actual four-sum input assertion, proves the complete actual input-to-output basis
action through the maintained multiplication fold, excludes fresh records from
the actual output assertion, and reuses the existing record-forgetting semantics.
The shared `FiniteFamilyWriter` envelope is also used by the loaded-cell adapter.
Ordinary integration of the new outer writer owner passed in the 4,079-job aggregate. Its complete
standalone row still needs a decoder from its own parsed requirements into layout
and child table premises, input-readiness derivation, and assembly with the already
proved actual outer channel. The final `post_of_channel` lemma explicitly assumes
that channel equality; it is an assertion adapter, not the missing full row proof.

### Earlier checkpoints (superseded by the current results above)

`HoareSourceCorrectness` now passes all three direct clean gates, without warnings
(`source-correctness-direct5.log`). Its full parsed eight-statement run establishes
the actual authored ensures, the actual named event probability at least 1/16,
and `ValidState` of that same output. The premises are only the actual parsed top
requirement and scalar/array/physical-record input bindings. Earlier failures
below are superseded for this direct check, but the ordinary capstone and
canonical `SemanticAt` wrapper still need integration.

`HoareLoadedStateAction` passes its two direct gates for actual two-pass and full
outer-fold word values, including padding in the partial final source window.
`HoareLoadedStateSource` passes two direct gates tying the actual new source
post-expressions to those recurrence values. The full coherent writer contract
is still outstanding; scalar expression agreement alone is not that contract.

Fresh capstone integration exposed a real two-reader compatibility issue:
the new `geModStep`/`geModState` definitions had been appended after gadget/spec
declarations. QParamSpec reflection accepted them, but both maintained QParam
`prog_env`/`prog_def` readers rejected that placement. The definitions now follow
`geMulW` before the program declaration; the language and circuit bodies are
unchanged. A fresh smoke check now exercises all four readers and passes
(`loaded-state-both-readers.log`). The failed ordinary batch is recorded in
`ge-source-correctness-fresh-build.log`; full integration still needs a rerun.
Checking only a specification reader is insufficient source validation.

Follow-up design issues exposed by this step: the circuit and specification
readers disagree on accepted declaration placement, and Lake does not record
their source-file reads automatically. Both make cached proof results easier to
misinterpret. A shared validated source front end and declared build dependencies
would remove these failure modes; this proof change preserves the current grammar
and uses deliberate fresh-reader coverage instead.

The legacy name `gModExpIdealLoaded` also remains misleading: its new exact row
describes the finite-register arithmetic actually executed, while comparison with
ideal modular arithmetic is a separate approximation theorem. The name is retained
to preserve existing source and proof interfaces during semantic closure; a later
coordinated naming cleanup should make that distinction visible.

Aggregate review also confirms that `Gidney2025/FullSemanticCorrectness.lean`
does not prove the Gidney2025 source outcome: it explicitly assumes
`hMeasuredOutcomesRow`. `AllShorVersionsBornBound` and
`ShorSucceedsWithBoundedProbability` likewise convert assumed outcome rows into
numerical statements. Their names can be mistaken for discharged program proofs.
Rename or consolidate these as conditional outcome/recovery adapters in a later
call-site cleanup, retaining their useful arithmetic and negative controls. They
are not evidence that the two remaining program outcomes are proved; the new
GE2021 `HoareSourceSemantic` endpoint has no assumed outcome-row premise.

The canonical/draft program and complete top-spec equality pins were extracted
from `ZeroTableRegression` into `HoareBindings`, preserving their original parsed
declaration namespaces and regression aliases. All four source-binding gates
pass in the new ordinary fresh build. This avoids importing zero-table execution
regressions merely to identify the canonical success target. The import graph
remains acyclic. The ordinary batch also rebuilt the unchanged resource chain.

The actual packed recurrence evaluator now passes twelve direct clean gates in
`HoareLoadedStateValue`, including evaluation with fuel growing linearly in the
number of outer steps, packed-word bounds, and both output projections. Temporary
reflection copies were removed after validation against the maintained binding.
Its action-to-recurrence bridge and complete parsed quantum-row adapter are still
pending. This is not yet proof of every intermediate contract.

`HoareSourceState` now checks the exact coherent arithmetic-plus-IQFT density
with its normalized saved-record history (two direct clean gates, subsequently
ordinary fresh build job 3929). The full
`HoareSourceCorrectness.parsed_program_correct` is assembled from that equality,
the parsed success requirement, and the two actual terminal calls. Its statement
has only source requires and input bindings as premises, but it is not yet
validated. It must not be advertised as a completed whole-program theorem.

The repaired ordinary fresh batch rebuilt every dependency successfully, including
the complete source requirement-to-prefix success theorem, terminal event and
cleanup, initial-state uniqueness, terminal validity, all twelve loaded-state
evaluator gates, and all four shared record-validity gates. The batch failed only
in `HoareSourceCorrectness`: conversion of the literal probability threshold,
scalar function-update simplification, and then record-marginal sum matching.
These are recorded as failed integration attempts, not accepted capstone proofs.
`parsed_assertions_exact` and `parsed_post_of_event_bound` now pass direct checks.

`HoareSourceValidity` passed all three direct gates and ordinary job 3929 in
`source-validity-vent-build.log`: actual arithmetic norm, actual IQFT norm, and
physical validity of the normalized saved-record mixture follow from the parsed
source requirement. It adds no normalization, channel, or probability premise.

Gidney2025 `HoareVent` passed six direct clean gates (`gidney-vent-direct8.log`).
It proves the complete parsed `ventCorrectAt` semantic row with both binders,
its actual classical record assertions, and arbitrary spectator states. Its
actual parsed call/lowering adapter is included in `HoareAudit`; ordinary
integration is running. This does not close the Gidney2025 full program outcome.

The arithmetic-reference identification is now proved: `HoareArithmeticReference`
passed ordinary build 3899 with eight clean gates. Its reference is exactly the
existing `idealCosetKet`, including exponent reversal and the final active-register
choice. This was a missing connection in the earlier entries below, not an assumed
state equality.

`HoareSourceArithmetic` and `HoarePreparationRequires` passed ordinary build 3878
(eleven and four clean gates); the same build checked all twenty-six gates of
`HoareLoadedCellSource`. `HoareSourceComposition` and `HoareTopPhaseRequires`
passed ordinary build 3873 (six and two gates). The source composition associates
the actual eight parsed statements around the first-five prefix; its arguments
are command-lowering pins, not supplied semantic correctness.

`HoareSourceArithmeticError` passed ordinary build 3912. It proves the actual
first-five prefix followed by the actual IQFT differs from the proved ideal input
with the same normalized saved-record mixture by at most 1/16 for any common
computational-basis event. Prefix semantics, ideal-reference identification,
normalization, support comparison, and IQFT isometry are discharged internally.
The same build checked ten `HoareIQFTIsometry` gates, including commutation with
arbitrary one-wire matrices outside the exponent band.

`HoareArithmeticRequires` passed ten clean gates and ordinary build 3880
(`source-requires-terminal-build.log`): the exact first-five channel follows from
the actual parsed top requires plus caller/context scalar and array bindings.
No separate arithmetic correctness, geometry, table law, fresh-record, or
prepared-state premise remains at that endpoint. The same build checked all
fifteen `HoareSourceComposition` gates, including actual terminal parameter
evaluation and extraction of the fifth-call lowering from the successful prefix.

`HoareArithmeticReadoutSupport` passed two clean gates and ordinary build 3896
(`source-readout-support-build.log`): the actual arithmetic family and
actual IQFT retain zero at every untouched physical spectator. This supplies
coefficient support for the future readout records. `HoareExponentEventTransport`
passed six clean gates in the same ordinary build, extending
the maintained parsed measurement and residue-readout laws to arbitrary coherent
input with the normalized old-record mixture retained. The generic record-mixture
cell frame was subsequently extracted verbatim from `ZeroTableProgram` to the
existing `Hoare.MeasuredUncompute` owner. The original namespace is an export,
not a duplicate proof; both the shared owner and original caller check.

`HoareSourceArithmeticSuccess` passed ordinary build 3933, proving the actual
first-five prefix plus IQFT attains the named nonzero EH good-pair event with
probability at least 1/16. The same build checked `HoareSourceTerminal`, which
derives every actual terminal call parameter and layout condition internally
and transports that named event through both final source calls.

`HoareSuccessRequires` passed eight clean gates in the preceding ordinary batch;
its factor witnesses, inverse, dimensions, period guard, and padding budget all
come from the actual top requirement. `HoareSourceSuccessRequires` passed its
direct capstone (`source-success-requires-final.log`), eliminating every extra
numeric hypothesis from the prefix-plus-IQFT success theorem. It awaits ordinary
integration. That preceding batch also checked all ten `HoareFinalCleanupRequires`
gates; the overall batch failed only on a notation typo in `HoareSourceTerminal`,
which was repaired and passed in build 3933. A partial batch is not recorded as
a successful complete build.

`HoareInitialState` passed three direct clean gates: the actual all-zero source
assumption plus existing `ValidState` forces exactly `zeroKet * zeroKetᴴ`.
`HoareSourceCleanup` passed its direct capstone: actual final source calls establish
the actual top ensures assertion, using source geometry and the generic spectator
support invariant on the retained normalized record mixture.

The final source event lower bound and parsed ensures are still being assembled.
The old `gModExpIdealLoaded` zero-exponent assertion did not describe its actual
Hadamard-prepared caller. It is now replaced in the shared `.prog` source with
an explicit coherent arithmetic recurrence and constructive guards; bodies and
resource columns are unchanged. Its scalable-fuel evaluator and parsed row
adapter remain in progress, and the new source still needs the deliberate fresh
reader integration build. The exact command proof above must not be confused
with closure of every intermediate source contract. Gidney2025 and CainXu2026 full
program outcomes also remain open. No `.qppm` work is counted toward these gaps.

Direct PPM binding and compilation imports were removed from the source `Audit.Hoare`
umbrella. Their files are preserved for handoff. No PPM artifact is the success criterion
for this task. The pending logical-width `BoundContract` changes are unvalidated and
must not be mistaken for source semantic progress.

`ReadoutEventFrame`, `HoareResidueReadout`, and `HoareIdealOutcome` passed ordinary build
3823, including thirteen clean proof gates. The final theorem proves the actual parsed
IQFT/exponent-measurement/residue-readout suffix has the named source event probability
at least 1/8 on the explicit ideal two-coset input state. It assumes neither an output
distribution nor a successful arithmetic prefix. The exact arithmetic prefix and its
quantitative comparison are now proved below; identifying that comparison's modular
reference with this particular readout input and composing the whole source remain open.

`HoareLoadedLoop` passed ordinary build 3842: exact data fold, source-window decoder,
and the actual parsed loop with its moving table and record offsets. `HoareLoadedPass`
passed ordinary build 3853 and three clean gates: actual loaded-cell channel existence, canonical
quantum range composition, and the actual parsed `gMultiplyAddRwLoaded` channel.
The latter has no caller-supplied cell-correctness or lowering premise. It explicitly
retains the normalized record mixture and the exact table-driven accumulator fold.
`HoareLoadedComposition` passed fresh ordinary build 3865 with five clean gates,
including the actual two-pass source lowering and exact coherent channel with both
record histories. `HoareLoadedModExp` passed ordinary build 3847 with seven clean
gates: the actual parsed outer-loop channel has no supplied multiplication-correctness
or lowering premise and retains all records and alternating source/target roles.
Neither result identifies finite-register arithmetic with ideal modular arithmetic.

`HoareLookupAddWriters` passed ordinary build 3753 with seventeen clean gates against
the actual `.prog` columns, including their amplitude families and arithmetic output
writer. This is a local prepared-family row; the stronger global-family channel used
by the loop is proved separately against the same parsed gadget. The source row
capstone `HoareLookupAddSource` passed seven direct clean gates, including the actual
parsed source `specTriple` with lowering obtained internally. Three loaded arithmetic
rows now state coherent arithmetic results, constructive table laws, fresh records,
and correlated spectators. A script confirmed all 35 resource columns and all 36
gadget/program bodies are unchanged. The first fresh-source build caught a multiline
quantifier formatting error in these rows. Joining the split quantifier fixed it within
the existing grammar; both `parseChecked` and `parseSpecFile` now pass, including the
three actual universal-amplitude binders (36 expanded spec blocks). The second fresh
ordinary GE build passed (3865 jobs), including all seven `HoareLookupAddSource` gates.
The loaded-cell source adapter `HoareLoadedCellSource` passed all twenty-six direct
clean gates (`loaded-cell-source-direct9.log`), including its actual parsed-call
`specTriple` for every amplitude function, with geometry and both table guards
decoded from requires. Its ordinary integration is running.

`HoareLoadedSupport` passed ordinary build 3850 with eleven clean gates: actual physical
loaded permutations, the two-endpoint discrepancy, injectivity of both coset seeds,
and exact physical support cardinality. Shared `UniformSupport` passed five gates in
that build. The concrete two-coset coefficients and normalization are directly checked
in `HoareLoadedNormalization`, which also passed ordinary build 3853 and five gates.
`HoareLoadedPassError` passed five direct gates: actual window-fold support discrepancy,
explicit table-window residue, and the normalized two-coset pass error bound. Its
ordinary source refresh passed in build 3865. `HoarePassResidue` then passed ordinary
build 3861 with twelve gates, connecting source table rows to seed-independent pass
endpoints, inverse clearing, and exact basis/support/ket seed-role reindexing.
`HoareModExpSupport` passed five direct gates for the concrete two-pass support bound
`4*numWinMul*(2^expBits*2^cm)`; its ordinary build passed (3862 jobs). The global arithmetic
support induction has now passed in `HoareModExpError`, retaining a linear count budget.
These results do not yet establish the full source program's success bound.

`HoareSourceArithmetic` passed eleven direct clean gates
(`source-arithmetic-direct2.log`): it extracts the actual fifth source
call and the actual first-five-statement prefix, proves literal caller evaluation
and sequence association, and composes preparation with the measured arithmetic
channel using canonical `Triple.seq`. It starts with the source's
all-zero density, derives clean carry/workspace/record inputs from the prepared
family, and retains the complete record mixture. It still exposes scalar caller,
layout, and table hypotheses; those are not yet a complete parsed-requires adapter.
The initial direct check caught an incorrect guessed argument AST: the parsed
zero record offset is already simplified to `ctrl + 1`. The corrected pin was
read from the actual source AST, and its scalar evaluation is now proved directly.
No source change was needed for this proof-side error. Ordinary integration is running.
`HoareModExpError` is separately
proved with thirteen direct clean gates (`ge-modexp-error-check.log`): global
support telescoping, both vector normalizations, the quantitative comparison,
and an event-error bound of 1/16 extracted from the actual source padding clause.
Its event adapter retains numeric geometry, actual table values, and a shared
isometry; it has no assumed coefficient, normalization, support count, or output
distribution. Ordinary validation passed in build 3882. `HoareLoadedPreparation` has also
passed all eighteen direct gates (`loaded-preparation-final.log`), including the
actual four-statement prefix, exact prepared density, unit norm, and continuation
lowering, and passed ordinary build 3882. `HoarePreparationRequires` passed four
direct clean gates (`preparation-requires-first.log`), including the actual source
prefix from parsed requires with only scalar caller agreement and the physical
dimension pin. It has no separate layout, inverse, capacity, or output premise.
`HoareSourceLayoutValue` passed ordinary build 3716 and four clean gates;
it contains the shared pure source width/zone evaluators with no cell-proof import.

`HoareIQFTIsometry` passed eight direct clean gates (`iqft-isometry-direct5.log`).
It proves genuine isometry of the actual `giqftMat`, using the maintained
well-typed-gate unitarity theorem, and proves the actual IQFT channel commutes
with the normalized arithmetic-record mixture. The latter is derived from
off-band gate commutation and the existing `cEval_mix`; it is not an assumed
record-independence condition. Ordinary validation passed in build 3882.

The `gModExpIdealLoaded` source row still has the old zero-exponent cleanup
assertion. That row cannot compose with the actual Hadamard-prepared caller.
The exact command theorem is real progress but does not silently repair that
QParamSpec interface. A coherent source contract and its checked adapter remain
required. Any recurrence used there must have a proved sufficient evaluator fuel;
fixed fuel is not adequate for an unbounded outer-loop count.

The Gidney2025 audit confirmed a source-specification bug in `ventCorrectAt`: the old
universally quantified numeric `requires` demanded the same fixed record store equal
every `mr`, hence both 0 and 1 at width one. A clean Lean diagnostic proves the old
precondition impossible for every numeric record store. The source repair moves record
agreement into both physical state assertions, leaving circuit bodies and resources
unchanged. Fresh source pins and normalized physical inputs for both record values
passed four direct gates. The actual parsed `bitAnd` evaluator and phase coefficient
passed seven direct gates. A fresh ordinary Gidney2025 source build passed (3795 jobs),
including the repaired row, its valid physical inputs, and the evaluator proof.
This is a local formal contract defect, not evidence against the published paper.

CainXu2026 remains in scope. `HoareCompute` passed four direct gates for the universal
forward `qclaCompute` source contract, using the existing arithmetic theorem and safe
local basis-to-Hoare lifting, plus an inhabited actual source-precondition witness.
The module also passed its ordinary build with all four gates, despite the independent
GE reader failure in that batch. This is a basis-labelled Block contract; a full
coherent arithmetic contract and outcome theorem for that program are not established.

The resource-lane review also found misleading historical comments claiming a numeric
cost example checked every `requires` conjunct. Those examples include record bases
below the control, contradicting the source's current record ownership requirement.
Their circuit-cost equations remain valid; they are not semantic admissibility witnesses.
The notes are being corrected without discarding the general cost proofs.

`Hoare/MeasuredRange.family_channel_range` passed its clean gate and ordinary build. It extracts the
repeated normalized-record range induction, using only `Triple.range`,
`Triple.exactState`, and the existing `family_channel_mix`. The inner multiplication
pass and outer exponentiation loop reuse this rule. Each caller must still establish
the actual input ownership and data-action commutation for old records. This is a
derived proof interface, with no additional circuit semantics or axioms.

The remaining `gModExpIdealLoaded` source row still describes a zero exponent and
cleanup, while the actual program calls it after exponent Hadamards. Its name also
obscures the distinction between finite-register arithmetic and the ideal modular
reference. The new exact parsed-loop theorem must not be advertised as proving that
old row provides a sufficient coherent interface. A usable top arithmetic contract
still needs its authored recurrence or approximation statement and a proved evaluator
fuel bound if recursive source definitions are used; a fixed fuel of 64 is inadequate
for an unbounded number of recursive multiplication steps.

`HoareLoadedPreparation` is proving the actual two-coset/Hadamard/control prefix,
including exact vector output and normalization, from the maintained arithmetic and
Hadamard semantics. Its mathematical helpers have direct clean checks; source lowering
and a continuation form are being checked. `HoareSourceArithmetic` is a pending source
assembly owner: it pins statement five and its physical record rebase, composes the
first five statements, and derives arithmetic input ownership from the produced family.
Neither pending owner is yet part of the checked aggregate target.

The continued build audit confirms two ownership problems. `Semantic/ChainUnlookup`
imports the broad Gidney2025 `LookupPPRow` chain to reuse release facts, so small GE
changes rebuild another paper's source proofs. Also, physical support arithmetic
imports `HoareLoadedLoop`, whose file combines pure fold facts with parser and resource
pins; it thereby inherits the full source proof closure. A later extraction should
move the existing pure declarations into a source-independent owner, preserving their
statements and proofs, while source adapters retain the actual parser pins. No such
large ownership move was attempted during the active source-correctness proofs.

The narrow `HoareModExpSupport` ordinary build discovered stale shared dependencies
after the preceding successful leaf builds and is rebuilding them. Missing temporary
olean imports prevented several new direct checks from reaching elaboration; those
failures are cache availability events, not proof acceptance or refutation. Earlier
successful logs remain snapshot-specific. Final aggregate validation must run after
all modified owners and actual source readers are stable.

## Checked mathematical progress

`Basis/CosetAdditionValidity.lean` now proves the existing relocated adder's full-register
action on arbitrary coherent finite sums. A coset addition's error is exactly zero or the
difference of its two endpoint basis vectors. The normalized squared vector error is at
most `2 / 2^cm`. This is a single-addition theorem. `Basis/PermutationOverlap.lean`
now proves the finite-support composition bound from per-step symmetric differences.
`Basis/PureEventDistance.lean` proves a dimension-independent Born-event bound with
constant one. Both passed ordinary Lean builds and their clean gates. The actual arithmetic
circuit must still satisfy the support/permutation hypotheses; those are not parser facts.

`Shor/EkeraHastad/ModularLabels.lean` connects the public modular bases to the integer
exponent `A-(p+q)*B`, proves fibre equality under the parsed finite-order guard, and regroups
arbitrary complex amplitude sums into the existing `ehE`/`ehBe` fibres. The subsequent
`ModularFourier.lean` normalization and phase identity passed an ordinary build as well.
Connecting the actual parsed circuit to that Fourier sum is still required.

`HoareArithmeticBudget.lean` passed a direct Lean check: the actual parsed top-level
requires clause supplies `1024*(2*numMults*numWinMul) ≤ 2^cm`. Under explicit per-step
support conditions, it derives event error at most `1/16` without assuming an aggregate
error bound. Its ordinary integration build is running. This theorem does not claim the
unproved support conditions hold for the whole Shor program.

## Allocation defects and repair

The GE artifact emitter previously refused binder-dependent fresh-ancilla widths. The
source compiler, scoped-call inliner, and internal-record allocator must agree on safe
loop bounds; fixing just one does not repair the execution path.

`QParam/ExprBounds.lean` proves a conservative upper bound using the existing natural-valued
expression evaluator. Successful bounds remove the loop binder and preserve all other
symbolic parameters. Independent expressions retain their original syntax. Division and
remainder are bounded by their numerator even when the denominator is zero. Array-dependent
bounds are explicitly refused. The source compiler, scoped-call allocator and internal-record
allocator have been migrated. The central allocation modules and concrete cursor regressions
passed ordinary builds. Certificate/client integration remains in progress.

The OCaml interval routine had a related natural-division bug: a denominator interval
containing zero invalidated both endpoint estimates. The repair uses the numerator upper
bound and lower bound zero in that case. The isolated `loop_allocation` executable passed,
including nested division-dependent allocation and noncollision checks. This does not
establish whole-compiler equivalence with Lean's more conservative bounding algorithm.

`QParamPPM/ToCirc.mWidth` previously multiplied a nested loop length by a body width still
containing the loop binder. Its outside cursor could therefore reuse records. Its repair
uses the same expression bound and requires success in the actual allocator. The total
resource-expression API retains the raw expression on unsupported cases, but the allocator
refuses such cases; no correctness claim may use that fallback without a successful
allocation. Placement hygiene and register separation remain explicit certificate duties.

## Source binding and validation

A strict same-file `.qppm` gadget/program contract binding now retains the body, parameters,
parsed state/outcome clauses, complete resource column, and compilation obligations together.
It refuses absent or duplicate gadget/spec declarations. Program record bases are retained
from the actual header and pinned in the compilation interface. Parsing is not proof of any
obligation. The freshness helper now includes `.qppm` readers and paths. The latest guarded
resource extension uses the selected parsed `SpecBlock.pre`, including binders, and the
existing execution-context interpretation. Its new regression writes a nonuniform loop's
measurement total as an explicit QParamSpec sum in `.qppm`.

## Additional bugs and unsupported artifact claims

- The old export counter multiplied trip count by a body expression containing the loop
  binder. GE's `m`, `i`, and `u` leaked into the exported resource and synthesis-error fields.
  A new export admission check rejects these expressions; a proof-capable summed counter
  or explicit authored total with its parsed defining equation remains necessary.
- Eight rounds of memo iteration were not a fixed-point guarantee. The emitter now orders
  acyclic dependencies and refuses recursive/missing dependencies instead of writing an
  incomplete total. A recursive QROM needs its actual resource recurrence discharged.
- An unresolved synthesis request does not specify physical measurement/frame counts.
  The exporter now refuses to price it as zero; a concrete implementation and its error
  proof are still required. No arbitrary dyadic rotation is silently made Clifford+T.
- A CCZ state was counted as one T state. Export admission now rejects this unsupported
  resource case rather than perpetuating that unit mismatch.
- Export failures formerly returned exit status zero. They now propagate a nonzero status,
  including unknown-unit and parser/refusal failures. The unknown-unit negative control
  passed. Per-file failures are still reported while the remaining selected files run.
- Quantum error suffixes were appended to the first physical line of a multiline
  `ensures`, inside the assertion. The emitter now uses complete logical clauses;
  its focused parser regression passed. Targeted GE export correctly exits 1 on
  the unsupported varying `powerProduct` count and does not replace the artifact.
- The standalone spec audit duplicated the maintained semantic reader and name walkers.
  Those copies were removed. The updated script, including the shared outcome-error
  reader, passed direct Lean checking.
- The older `IdealQFT/UnlookupChannel` source no longer matches current explicit record
  slots despite an old `.olean` being present. New release work uses the maintained
  `MeasuredUncompute.phaseRelease_pair_cancel` and actual source lowering. Stale compiled
  files are not accepted as proof of the current source.
- The old `gLaRunwayAt` row specified cleanup but omitted the data update and coherence.
  The actual source row now contains the per-piece modular sum, complex amplitudes,
  explicit clean records, and table/phase truth conditions needed to compose lookup,
  addition and unlookup. Its parsed-column and definition pins passed direct checking;
  fresh source integration is running. Its full semantic proof remains open.

`Basis/CosetSupport.lean` passed its ordinary build and eight clean gates. It supplies
the local `2*R` support-discrepancy bound for the actual relocated adder, and proves
exact tagged support cardinalities. Embedding spectator tags into the full physical
register and connecting the actual lookup table to each local addition remain separate
proofs. All four migrated loop-certificate callers passed ordinary builds; the first
integration batch's two failures were the subsequently fixed DJ width simplification
and fixture comparison spelling. Their follow-up module build is running.

### Further checked composition work

- Fresh GE source readers, `HoareProgram`, `HoareGeometry`, `HoareArithmeticBudget`,
  `HoareLookupAddContract`, and `TableContractRegression` passed the targeted freshness build.
- The follow-up binding/allocation batch passed (3986 jobs), including final duplicate/orphan
  spec refusals, guarded resource fixtures, and both affected DJ/Grover allocation clients.
- `HoarePPReleaseCoh` and `HoareRunwayValue` passed ordinary builds (3781 jobs). The former
  proves the actual parsed release call on arbitrary coherent complex families, with its
  explicit normalized record mixture, preserved address, and completely cleared workspace.
  The latter pins the parsed packed addition expression to the existing single-piece adder.
- `Basis/MixedEventDistance` passed its ordinary build and eleven clean gates. Its bound applies
  to the actual normalized record mixture after a common isometry. Equating the ideal mixture's
  event with the pure EH event still requires the source event's independence of those records.
- `Basis/PhaseTablePacking` passed its ordinary build and seven clean gates. It uses mathlib's
  natural-number/finite-bitset equivalence and the existing ANF inversion, and proves that
  packing bit coefficients cannot introduce carries between the stored coefficients. The GE
  power-product/grid specialization and source scalar-evaluation pins are being checked next.

### Constructive phase correction and source arithmetic

`HoarePhaseTablePacking` has now passed all eight clean gates and an ordinary build. Its
`packed_grid_parity` theorem proves the parity used by the existing CZ grid, for arbitrary
lookup tables and addresses. It includes the low/high selector split and packed-word bit
extraction; it assumes no phase-cancellation law. `HoarePhaseTableSource` also passed its
ordinary build and six gates, evaluating the actual parsed `gePhaseCoeff`/`gePhaseWord`
definitions and deriving the packed table equality from the source `SProp'` guard. Their
application depth is constant (four), independent of table width.

`HoarePowerProductCoh` passed eight gates and an ordinary build. It proves the actual parsed
power-product call on arbitrary complex families, including every off-diagonal pair, using
the canonical `Triple.range` and existing gate actions. It supplies all computed monomial
wires and the preserved address. The maintained `pp_inner_lower`, `pp_outer_lower`, and
`pp_lower` were generalized to the caller's array environment and independent lowering
environment; previously they were needlessly fixed to an empty array environment. Existing
basis semantics remain reused. Its source parse and lowering pins also passed.

The recorded-pair-to-mixture conversion was moved into `Hoare/MeasuredUncompute`; PPR's
private duplicate was deleted. The shared module passed an ordinary build. PPR now also
has checked transport through an existing earlier-record mixture, appending its
fresh records. PPR and the table-driven phaseup capstone passed their ordinary integration
batch (3792 jobs). The five-call unlookup composition passed its first direct check.

`Basis/ReadoutEvent` and `Basis/ReadoutRecordFrame` passed ordinary builds (ten and four gates).
They identify the existing parsed event probability with physical-bit-order diagonal
selection, and prove invariance of data-band readings under the actual disjoint-record
mixture. The old bit-word fold lemma was extracted from CainXu's `QclaCarry`, whose remaining
wrapper also passed its ordinary build. The final named GE event specialization is checking.

The generic piece-count evaluator in `HoareRunwayValue` is now public and clean-gated so the
source-window evaluator can reuse it rather than repeat the same two-definition calculation.
That shared module passed its ordinary build. `HoareWindowValue` passed six clean gates
and its ordinary build (3810 jobs): it connects
the actual weighted source-window expression, including last-window zero padding, to the
existing `WindowedArith.windowed_modProductAdd` theorem.

The new authored-resource interface and generalized strict contract binder passed their
ordinary build (3827 jobs). They interpret numeric resource fields through the existing
QParamSpec `SExpr` evaluator, preserving legacy APIs. A pending GE export is in progress;
allocation reservations and unresolved synthesis profiles are explicit obligations. The
freshness script recognizes both new authored contract macros and passed Python compilation.

The new checked modules are imported by `Audit.Hoare`; a full integration build is still pending.
The old GE `.qppm` artifact is still stale. Full success is not yet established. In particular,
the complete lookup/add/unlookup chain, source event identification, and explicit synthesis
realization remain to be connected through the authored contracts.

### Full unlookup, source tables, and the Fourier action

`HoareUnlookupCoh` passed its ordinary build (3798 jobs), with three clean gates and no
warnings. It composes the actual five parsed calls. For an arbitrary complex amplitude
family it clears the lookup positions, restores both PP workspaces, and produces the exact
normalized mixture on the single contiguous record range. The phase relation is the
constructive packed table relation proved above. Ordinary rebuilding found one legacy
`ChainUnlookup.pp_row_at` call that could no longer infer the generalized array environment;
the caller now explicitly supplies its existing empty array environment.

`HoareReadoutEvent` passed its ordinary build and fourteen clean gates. It identifies the
actual parsed GE success event, derives its geometry from the actual top requirement, and
marginalizes earlier release records. `HoareModularIQFT` passed its ordinary build (3759 jobs)
and six gates: the actual parsed IQFT matrix acts on arbitrary entangled backgrounds with
the correct two reversed exponent bands and exact Fourier coefficients. Its modular fibre
identity reuses `ModularFourier`. The physical two-coset marginal and actual exponent
measurement transport are still in progress; coefficient algebra alone is not the outcome proof.

Five generic finite Born/fibre/normalization lemmas were extracted from `Vanilla/OutcomesOrbit`
to `Basis/FourierReadout`, which passed its ordinary build. The old owner retains thin
wrappers. Its first wrapper build exposed an accidental transitive import of `QParamBridge`;
the explicit small import fixes that and a direct recheck passed. Ordinary recheck is running.

`HoareModularTableValue` passed thirteen gates and an ordinary build (3748 jobs). It evaluates
the actual parsed `geExpWord`, `geFactor`, and `geTableValue`, with nonnegative subtraction
proved from the window-alignment guards. It consumes the actual QParamSpec table equality
and pins the spec array to the program array. Packed addresses split into exponent and source
bits; the actual window table entries sum to the maintained modular multiplication. Swapping
`g` and `gInv` provably inverts either exponent branch, and the negative second-pass table
clears the old logical label. `HoareExponentTableValue` is connecting their products to the
logical two-register exponent, reusing maintained reversal/windowed exponentiation proofs.

The strict pending exporter found thirteen **reachable** helpers without semantic rows;
their previous `.qppm` fallbacks had only verification/resource fields. Explicit coherent
source rows have now been authored, and their nontrivial Cuccaro carry formulas were checked
against the existing gate semantics in all small cases (widths 1–4). This is a regression
check, not a universal proof of those new rows. The exporter also found that its indentation
loss silently removed exact rows on round-trip; that bug is fixed and strict all-row binding
is running. Fresh GE source-reader builds must follow the stabilized source changes.

The supported top path uses `gSep = pieceLen = bits`. The full lookup/add/unlookup theorem is
being closed at that geometry using the existing lookup and relocated-adder semantics.
The upper loaded-loop specs still promise only cleanup from zero exponent inputs; those
must acquire explicit coherent arithmetic outputs in the canonical `.qppm` proof path.
Full semantic success and physical synthesis correctness remain unproved.

### Canonical coherent contracts and loaded arithmetic (continued September 6)

The canonical `GE2021.qppm` is now regenerated, with all 33 reachable gadget contracts
and the program retained. `QppmBindings` parses one shared bundle and kernel-checks the
exact selected bodies and parameter lists for all 34 entries. The most recent freshness
build passed 3828 jobs and five clean binding gates after the coherent row changes.
This establishes the attachment of obligations, not their semantic discharge. The exporter
refuses to replace differing authored contracts without explicit replacement mode.
Physical emission still refuses unresolved allocation/synthesis obligations; its refusal
test leaves the canonical artifact unchanged.

The resource interface had an actual placement gap: a program's `dataEnd` was independent
of its parsed quantum and classical widths. It now equals their sum. Gadget placement
includes parsed quantum writers, classical assertion bands, and outcome read footprints.
Two fixtures were corrected from dataEnd 2/embedding 3 to dataEnd 3/embedding 4 to match
their q=1,c=2 headers. The complete placement/binding regression batch passed 3831 jobs.

`HoareExponentTableValue` passed ten clean gates and its ordinary build (3767 jobs), then
the fresh source batch. It connects the product of the actual reversed exponent-window
factors to the signed modular label. `HoareTableRequires` passed four clean gates and an
ordinary build: actual top requires plus scalar/array bindings imply the needed table
entry, without an independently assumed table-validity fact.

`HoareLookupAddCoh` passed fifteen clean gates and ordinary build 3835. Its actual parsed
three-call channel preserves arbitrary amplitudes, performs fixed-width addition on the
accumulator, restores the lookup/addend and PP workspaces, and yields the exact normalized
record mixture. A cleanup regression in `HoareUnlookupCoh` was repaired by exposing the
existing `bandOf` representation before applying the shared append lemma; its three gates
also pass. `HoarePhaseTableContract` passed three gates and ordinary build 3761, including
extraction of constructive phase-table values from the actual bounded QParamSpec guard.

Two important coherent-interface issues were exposed. First, unrestricted amplitudes
include the zero state, for which a fixed raw Born probability 1/2 is false. This is a
counterexample to migrating a basis row to arbitrary amplitudes while retaining that
outcome clause; it is not a refutation of the original normalized basis row. The affected
coherent stage rows now state the quantum transformation with `outcomes none`, while the
channel proofs retain the exact normalized record mixture. `CoherentOutcomeRegression`
checks the zero-amplitude counterexample in three clean gates.

Second, local pure-marginal coherent rows alone do not authorize use on entangled
spectators. The maintained channel proofs support global amplitude families, but the old
rows did not expose that scope. Seven stage rows now include a shared spectator index,
correlated coefficients, and disjoint spectator interval writers on both sides. The
loaded lookup/add row now states its actual arithmetic output, explicit fresh records,
constructive table requirements, supported single-piece geometry, and the same spectator
coverage. `copyWindowTo` now explicitly quantifies the full coherent global input word.
These stronger authored rows are obligations; final row adapters are still being proved.

`HoareCopyWindow` now has fourteen clean gates and an ordinary build (3761 jobs). It
reuses the maintained cascade and canonical loop rule at arbitrary window widths, and
proves that copying commutes with an update on a disjoint accumulator. The loaded-cell
composition is being checked in `HoareLoadedArithmetic`; its source lowering already
checked, while the full coherent arithmetic theorem is in progress.

`ExpMeasureReadout` passed six gates and an ordinary build (3717 jobs); the actual parsed
`HoareExponentReadout` passed two. `CosetReadout` now retains both physical coset indices,
and `BandFibreProbability` connects their collisions to physical Born marginals. Their
ordinary build passed, as did `CosetBornProbability` and its three gates. The latter
eliminates the two normalized coset-representative sums exactly. Specialization to the
actual IQFT action and full multiplication-loop composition remain in progress.

The earlier `Vanilla/OutcomesOrbit` compatibility-wrapper recheck also passed (3756 jobs).
All these completed owners are being included in `Audit.Hoare`; the complete integration
build and full source/PPM/program success theorem remain pending.

### Loaded-cell closure and the record-aware loop interface

`HoareLoadedArithmetic` now passed seven clean gates and ordinary build 3974. The actual
five-call loaded cell has its literal source lowering pinned. Its coherent arithmetic
theorem invokes the proved parsed `gLaRunwayAt` channel and proves both copy cancellations;
it does not assume the middle channel's result. The output changes only the target word by
the packed source/exponent table addend, while retaining the exact fresh-record mixture.
`loadedAddAction_record` proves that prior-record flips commute with this data action.

The old private `xConj_superOf` and `family_channel_mix` helpers were moved out of
`HoareLookupAddCoh` into the maintained `Hoare/MeasuredUncompute` owner. The shared owner
and consuming lookup/add theorem passed ordinary build 3834. No additional channel
interpreter or probability definition was introduced.

There is an important distinction at this interface. Pure-spectator parsed assertions
do not literally imply the next pure assertion after records become mixed. The sound
derived call path first proves each row for its arbitrary amplitude family, then applies
the shared linear record-mixture rule with proved input stability and action commutation.
The canonical loop invariant is explicitly a normalized record mixture of the coherent
data family, and composition uses `Triple.exactState`, `Triple.seq`, and `Triple.range`.
It is incorrect to describe that path as a direct implication between the two pure rows.

`HoareQppmStageContracts` passed seven gates and ordinary build 3974: actual canonical
gLa/phaseup/unlookup requirements yield their constructive phase-table laws. Full parsed
quantum-writer adapters remain in progress. The copy-window canonical row adapter is also
being checked, using its full coherent word and the existing source evaluator.

`HoareCosetIQFT` passed eight gates and ordinary build 3774. Its maintained `idealCosetKet`
is the explicit two-coset modular-label reference vector. The actual parsed IQFT command
is proved to produce its Fourier family, and the actual physical band probability equals
the existing `ehProb`; there is no assumed output distribution. The next actual named
event/measurement theorem has a direct checked 1/8 bound and is awaiting final residue
readout composition and ordinary build.

The canonical multiplication-pass row now has an explicit coherent arithmetic result,
using the authored bounded-sum `gePassSum`, instead of cleanup from exponent zero. It
requires constructive table/phase entries, fresh records, and the supported single-piece
geometry. The updated canonical bundle passes all five direct binding gates. Its exact
data-fold invariant and parsed loop pin are being checked in `HoareLoadedLoop`.

The full-band spectator audit exposed a further physical-admission gap. If source `dim`
is forced to equal the compiler's physical dimension, naming `[0,dim)` leaves no room
for compiler ancillas under the required footprint bound. A focused repair is in progress
to distinguish a bounded logical source width from the physical dimension, reusing the
existing padded state interpretation. Universal resource APIs are retained; an instance
endpoint must prove the authored column in the same context as the compilation witness.
This repair is not yet reported as complete or as a physical correctness theorem.
