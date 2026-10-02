# Handoff — verified `.prog` → `.qppm` compilation, Shor as the driving example

**Current decision, 2026-09-14:** the user chose **explicit gadget-environment call semantics**.
The question in §4 is answered; do not ask it again. See §9 for the implemented route and the
remaining work. The earlier sections retain the prior session's evidence and traps.

**Goal.** A verified compilation from a QParam `.prog` to a QParamPPM `.qppm`. The final
obligation must live entirely in QParamSpecPPM, and must be discharged *mechanically* from three
inputs: the compiler-correctness theory, the encapsulation design, and the already-proved
specifications in the input `.prog`. Quantum algorithms are not to be reproved.

⚠ Read this file, then `ExamplesSpecLedger.md` beside it. The ledger carries the measurements;
this file carries the shape of the work and what to do next.

---

## 1. The architecture, as it actually stands

Two halves have to meet in the middle.

**Source half.** `Audit/Vanilla/` proves the semantics of `Shor.prog` from its own parsed
spec, through an eight-link chain up to `ChainShor.shor_correct_via_chain` and
`ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx`. This was already there.

**Target half.** `QParamSpecPPM/` compiles and certifies. The route is
`ProductionCompile.compileAt` (three passes) → `ProductionFrontend.build` (a `Draft`) →
`Draft.checked` (a `ScopedPacketProducer.Checked`) → `produce` (a `Packet`) → the saved `.qppm`
spec columns.

**The join.** A compiler endpoint consumes the source half as a premise of the shape
`∀ S, PendingCompiler.SourceAt … src S → <the parsed source row holds of S>`.

---

## 2. What is proved

| module | what it establishes |
|---|---|
| `ShorSourceRow.lean` | ★ Both parsed columns of `Shor.prog` — the quantum row and the outcome row — follow from the single `SourceAt` premise, at the block's own `blockCtx`. 11 theorems. |
| `ShorClauseTransfer.lean` | Every semantic clause of the saved `Shor.qppm` program block is the source's clause plus the compiler's emitted synthesis budget; the idle band is clean. 13 theorems. |
| `ShorStatements.lean` | The program decomposes into four right-nested top-level statements, written out as small terms and pinned against the artifact by one `rfl`. |
| `ShorCompileStages.lean` | `Shor.prog` passes all three compiler passes, at `tf > 64` and with the environment resolved. Pinned by `#guard`, plus both context traps. |
| `ShorDraft.lean` | Three of the four statements draft through `ProductionFrontend.build`, each under 3 GB. |
| `ProbeEmbedFrontend.lean` | The `.embed` path end to end: draft, discharged conditions, and an actual `Checked` certificate — for a bare embedding and for a loop over one. With a negative control. |
| `EmbedProducerWitness.lean` | Anti-vacuity for `Checked.embed`. |
| `ProbeDraftOffsetParameter.lean` | The measurement behind the draft-offset design. |
| `QParamSpecPPM/InputZeroClean.lean` | Cleanliness from a wire the precondition *names at zero*, the counterpart of `InputLocality`'s disjointness route. |

**`SourceAt` is definitionally the lowering hypothesis the chained source rows already take.**
`ShorSourceRow.sourceAt_is_the_rows_lowering` is `Iff.rfl`. That is why the source half was cheap.

### The producer changes that made the above possible

The draft layer could not express a child at a shifted data offset, so `buildDraft` rejected
`Circ.embed` — the one constructor in Shor's top-level program. Closed by giving `Draft` an
`off : GExpr` **parameter** and adding `Context.cfgAt`; `Context` itself is untouched. 22 files in
the production/guarded/backward/closed/QROM lanes were updated. Two earlier designs that added a
`dataOff` *field* to `Context` were reverted; see
`the-draft-offset-belongs-on-the-draft-not-in-the-context` in memory for why.

The generalisation forced out three real obligations that offset-zero had hidden: a loop-binder
side condition on the offset, run certificates checked at the offset, and wire bounds on the
actual wire.

---

## 3. What is NOT proved

- There is **no** `ppmSpecSat` or approximate spec triple naming Shor's `.qppm` program block.
  The compiled-program correctness statement does not exist yet.
- No `Generated` for the whole program: the fourth statement does not draft.
- The generated conditions have not been discharged for Shor. This is the bulk; Lookup, a far
  simpler program, took roughly fifteen milestones to reach the equivalent point.
- The approximation half is not established for Shor. The `truncate` policy *drops* the inverse
  QFT's parametric rotations and declares a budget; that the actual error stays inside the budget
  is unproved for a symbolic-depth rotation ladder.

---

## 4. ★ THE BLOCKER, and it is a design decision

| object | target nodes |
|---|---|
| Shor's program body, calls preserved | **89** |
| the same after `ScopedCalls.inlineAt` | **26,507** |

The saved `.qppm` already preserves gadget structure. **The verification route inlines, at 300x.**
The entire remaining draft cost is one call: the `!ctl!modMulMCP` twin that `ctlClose` generated,
which is `modMulMCP`'s whole call tree with a control on every gate. It alone exceeds 20 GB.

⚠ **Do not attack this as a performance problem.** Raising `-M`, tuning fuel, or making the
reduction cheaper leaves 26,507 nodes of obligations to discharge afterwards. The project's own
principle is that a caller cites a callee and never inlines it.

**What a cited-call route needs, scoped:**

1. `ScopedPacketProducer.Checked.call` takes the child's target as its own, so a source call is
   already tied to an *inlined* target at the producer layer. A cited rule is a new constructor.
2. ⭐ `PendingCertificate.Certificate.call` **does** relate a source `.call` to a *target* `.call`
   and is **used nowhere in the tree**. ⚠ Its `childEnv`, `childOff`, `body` and `target` are
   unconstrained by `name`/`args`; its semantic content rides in `Cp`/`Cs`, and syntax is tied to
   commands only in `Capsule`. Read it before relying on it.
3. ⚠⚠ `ToCirc.toCirc` and `Obligation.toCircFresh` **refuse** a target `.call` outright, resolving
   calls by `inlineCalls`. **The semantics inlines too.** A cited-call route therefore needs a
   denotation for a target-level call, and that is a decision about what the target language
   means — not a missing case.

**This is the question the next agent should put to the user before building.**

---

## 5. Framework consolidation already landed

- **`qppm_discharge_conditions [defs…]`** (`QParamSpecPPM/ProductionConditions.lean`). Twenty-one
  files hand-rolled the same six-line skeleton; only the program's own definitions vary, so that
  is the argument. Converted as a drop-in on `PauliSpecification`, `PauliSeqSpecification` (the
  merged-run conjunction shape) and both `ProbeEmbedFrontend` proofs.
  ⚠ **It does not cover the loop shape.** `PauliLoopSpecification` and `PauliCondSpecification`
  still spell their last branch out: their leaves carry the trip bound as an anonymous hypothesis
  that needs a *narrower* simp set than the caller's full list. An attempt to convert them was
  reverted.
- **`CompileDiagnostics`** (`QParamSpecPPM/CompileDiagnostics.lean`). `compileAt` returns an
  option, so a mis-assembled `Context` is indistinguishable from an unsupported program.
  `diagnose` names the refusing pass and separates the two real context mistakes from a structural
  refusal. `diagnose_silent_iff` pins it to `compileAt`'s own verdict, and it holds by
  construction because the diagnosis defers to that predicate. Exercised on all three real Shor
  contexts.

---

## 6. Traps that cost real time — do not rediscover these

| trap | symptom |
|---|---|
| `rfl` on a big `isSome` goal | 32 GB, no result. **`qppm_kernel_rfl` closes the same goal at 2.8 GB.** `rfl` normalises in the elaborator first. |
| resolve the program but not the environment | the scoper refuses, *inside a callee*, with the program's own node census all zeros. Use `Synthesis.resolveGadgets` on `Context.pgs` under the same policy. |
| `Context.tf = 64` | every example uses it; Shor needs `(64, 128]`. Silent `none`. |
| `maxMemory` as a `set_option` | silently unknown. It is a command-line flag: `lake env lean -M N <file>`. |
| a regex over `ProductionDraft.Draft` | also matches `GuardedProductionDraft.Draft` and `BackwardProductionDraft.Draft`. Guard with `(?<![A-Za-z])`. |
| a confirming experiment | stubbing the one refused gadget "confirmed" a wrong root cause, because the stub removed the unresolved nodes too. Control, do not confirm. |

---

## 7. Build workflow

- Warm isolated workspace: `C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
  **Snapshot first**, then build: the workspace only holds the previous closure.
  `python FormalRV/Audit/CompilationApproximation_2026_09_05/snapshot_reusable.py <ws> --target <module>`
- Lake: `C:/Users/yezhu/.elan/toolchains/leanprover--lean4---v4.29.1/bin/lake.exe`, `LEAN_NUM_THREADS=2`.
- One CLI build at a time per workspace. Other sessions share this checkout — preserve unrelated
  changes, and watch memory on kernel reductions (kill above ~8 GB unless measuring deliberately).
- Aggregates: `…PauliLadderPrograms` (9,296 jobs) and `…ShorProgramContracts` (4,072 jobs).
- Milestone: `python …/validate_checked_calls.py --milestone shor-program-contracts --evidence-dir <dir>`
  after copying the manifest and the aggregate build log into `<dir>` as
  `ReusableCompilation.sources.json` and `ReusableCompilation.build.log`.

---

## 8. Next steps, in order

1. **Put the cited-call question to the user** (§4). Everything else for whole-program Shor waits
   on it, and it is a language-design decision rather than a proof.
2. If cited calls are adopted: a target-level `.call` denotation, then a `Checked` constructor,
   then `Certificate.call`'s free fields tightened, then `buildDraft` citing instead of inlining.
   Shor's draft then stays at 89 nodes.
3. If not: the three drafting statements can be composed with `ProductionDraft.seq` into a partial
   whole-program draft, but the fourth statement remains out of reach, so this does not finish.
4. Independently of both: discharge the generated conditions for the statements that do draft, and
   extend `qppm_discharge_conditions` to the loop shape (§5).
5. Also independently: the approximation half — bound `truncate`'s actual error against the
   `synthEps` budget the artifact declares.

⚠ Nothing in this session is committed.

---

## 9. Update, 2026-09-14: explicit call semantics and compositional certification

The user's answer was: **"Develop explicit gadget-environment call semantics"**.
This supersedes §8 steps 1–3. There is still **no Shor `.qppm` correctness statement**.

### Implemented in QParamSpecPPM

- `CitedCallSemantics.Runs` gives a retained target call its meaning by exact gadget lookup,
  arity checking and capture-avoiding argument substitution. A finite child derivation runs the
  declared body. Identity calls and shifted calls under `embed` are supported. There is no rule
  for a nonidentity call map in this fragment.
- Ancilla names are private to each call. Record bindings and cursors follow the existing scoped
  allocator. **Do not infer private record bindings from private ancilla names.**
- Local regions must be call-free and successfully use the existing scoper and allocator.
  `Runs.sound` proves agreement with the actual scoped execution, and `Runs.deterministic` proves
  uniqueness of the allocation states and channel. The adequacy theorem derives an existential
  expanded term; expanded syntax is not an input to a caller certificate.
- `CitedCallPacket`, `CitedCallLoops` and `CitedCallProducer` compose existing resource/error
  capsules. Calls pin both declared bodies, parameters, arguments and allocation states. They
  retain the child's error. Sequence and loops use the existing amplification/error recurrence.
- `CitedCompile` runs the actual pending compiler and synthesis pass while retaining calls.
  `CitedCompilerCorrectness` derives the actual compilation and scoped execution, with the
  existing exact-source and approximate-source specification transports.
- `CitedCallDraft` assembles local production drafts, calls, sequences, embeddings and forward
  loops. It generates the call checks and loop interval/offset checks, and carries exactness and
  error summaries. Its `Generated.correct` joins a draft to the actual compilation and library
  resolution. It is an **assembly interface**, not an automatic callee-certificate lookup frontend.

### Evidence and limits of the witnesses

- `CitedCallWitnesses`: actual production Hadamard drafts, discharged conditions, a nested call,
  and two repeated calls with advancing ancilla and measurement cursors.
- `CitedCallControls`: argument selection, nonzero embedding, missing-name and wrong-arity
  refusal, refusal of a missing callee even at zero loop trips, and a symbolic loop of calls.
- `CitedCallApproximation`: a dropped rotation of arbitrary natural depth retains the proved
  positive error `2 * (pi / 2^k)` through the call and compiler endpoint. **This is not Shor's
  total approximation budget proof.**
- `CitedPauliCall`: the actual saved `PauliCall` pair. The old frontend generates only its
  declared callee body; the new draft assembly retains the caller's call. Generated conditions
  are discharged. The parsed target quantum spec follows from the original parsed source-spec
  premise, with the same explicit spatial assumptions as the existing endpoint. This is an
  alternate certification route for an already-covered example, not increased corpus coverage.
- `ShorCitedCompile`: the actual ctrl-eliminated source compiles through the retained-call stage;
  its resolved result has **89 nodes and four calls**, including `!ctl!modMulMCP`. This establishes
  syntax provenance only, not Shor execution, layout, a draft or a target spec.

Aggregate: `CitedCallContracts`. The existing validator now has milestone `cited-call-contracts`.
Evidence directory: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-calls-20260914/evidence`.
Backups are in the adjacent `before` directory. See the ledger for final validation measurements.

### Next work, concretely

1. Supply reusable callee-certificate families and make the frontend select them. The existing
   `ProductionFrontend` still inlines. Do not run it on the controlled twin to obtain that family.
2. Compose opaque syntax/layout summaries as well as quantum certificates. `LoopLayout` still
   contains unconditional scoping/counting/allocation witnesses for the body, even at zero trips.
   Its existence must not be established by reducing Shor's entire transitive call tree.
3. Extend structural production as needed: semantics supports conditionals and both loop folds;
   the new producer/draft currently supports local regions, calls, sequence, embed and `forRange`.
   The unused `PendingCertificate.Certificate.call` was not changed or adopted.
4. Discharge Shor's actual generated conditions and prove the total truncation error fits the
   printed `synthEps` expression. The loop-binder extension to `qppm_discharge_conditions` remains
   open. No approximation term may be erased to make an endpoint exact.
5. Emit/bind and discharge the whole-program target obligation in the saved `.qppm`. No Shor
   artifact or `verify` marker was changed in this session. Public legacy interpreters were not
   changed; use the new denotation/certification route explicitly.

The Pauli integration exposed a mundane diagnostic trap: its parsed `sourceGs` has type
`List GadgetDef`, so `sourceGs.find` does not resolve `GadgetEnv.find`. Use the qualified function.
Later reductions of that invalid declaration consumed minutes. Reducing the diagnostic heartbeat
limit exposed the first error; correcting the lookup restored a short check. Do not label such a
cascade a semantic or scaling limitation.

No Lean statements in existing modules were weakened. No algorithms were reproved. Nothing was
committed; unrelated work in the shared checkout was preserved.


## 10. Continuation: symbolic small callees and the truncation-array bridge (2026-09-14)

The user requested closing all gaps. **Whole-program Shor is still open.** The following work
closes local producer/condition gaps; it does not establish the saved Shor target specification.

- `CitedCallFrontend` selects exact source and target declarations and requests a typed body
  certificate. Both local syntaxes are checked for calls before the old frontend is used.
  Default body production refuses nested calls. Structural dispatch supports literal sequence
  association and embeddings. Missing body certificates remain refusal, with no inlining fallback.
- `ProductionConditions` now exposes the proposition behind a Boolean check before simplifying
  loop hypotheses. The existing Pauli loop and branch statements use the single tactic. Cited
  draft conditions are supported too. Substituted call arguments need `GExpr.subst` in the
  program-specific simplification list.
- `ShorLocalCallees` uses the actual `nparH` and `measurePhase` declarations from `shGadgetsCtl`.
  Its context has independent data limit D, ancilla base D, allocator record base R, and parity
  workspace M, with ambient dimension dim. Both retained calls have symbolic-size conditions,
  generated compiler/library pins and zero-error compiler endpoints, under their stated bounds.
  These are callee endpoints, not a proof of either parsed whole-program specification column.
- The H allocation requires three ancillas and nine allocator record slots per iteration.
  The saved six-measurement operation count is a different count. The earlier syntax-smoke-test
  context had equal ancilla and record bases and must not be used as an admission witness.
- `TruncationBudget` supplies an explicit positive error array with request index j mapped to
  `RzTruncationPacket.error (j-1)`. The actual compiler's request exponent k+1 gets source Rz error
  k. `ShorTruncationBudget` connects the saved rung expression at i,s (s <= i) to error (i-s+1),
  proves the inputs are supplied, and proves the value is real and nonnegative.

### Still required

1. Reusable callee families for the modular-multiplication hierarchy and inverse QFT, including
   opaque loop scoping/counting/allocation summaries. `LoopLayout` still has unconditional body
   syntax witnesses. Do not produce these by expanding the controlled twin.
2. The frontend still needs structural loops/branches and proved association adapters for retained
   calls. Its default provider deliberately only accepts call-free callee bodies.
3. The total error proof is not a sum of the local-array lemmas alone. `Bounds.seq` computes
   `b.idealAmp * a.error + b.error * a.targetAmp`; the existing exact local packets use conservative
   `ExactChannelBounds.factor` values. Prove sufficiently tight composition bounds against the
   saved additive annotation. Never assume those amplification factors are one or enlarge the
   annotation just to admit the artifact.
4. Assemble Shor's complete generated certificate, transfer its existing source specs, include
   resource/cleanliness/outcome obligations, and bind the human-reviewable target obligation in
   `Shor.qppm`. No target artifact or verify marker was changed by this continuation.

Aggregate: `ShorClosureContracts`; validator milestone: `shor-closure-contracts`.
Evidence and pre-edit backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-closure-20260914/`.
Final validation: 4,077 jobs, 103 exports, none missing or rejected; 2,919 manifest inputs,
753 actual target inputs, zero mismatches. Use `ReusableCompilation.build.log` and
`ShorClosureContracts.validation.json`; the other build log contains earlier diagnostic failures.
The Hadamard compiler endpoint uses a local heartbeat limit of 800,000 and passed with the
unchanged 8 GB Lean memory limit.

A diagnostic trap: a timed-out theorem declaration was followed by an ACCEPTS line reporting
an empty axiom list. The aggregate still failed. Require a successful whole build plus manifest
validation; individual ACCEPTS lines alone are not sufficient evidence.


## 11. Continuation: reusable retained-call layouts and structural drafting (2026-09-14)

The user emphasized a scalable route for all three paper audits. The new implementation guide
is `FormalRV/QParamSpecPPM/CitedCompilation.md`; it identifies the GE2021, Gidney2025 and CainXu2026
integration points and the exact evidence each layer must supply. **No whole-program Shor or
paper-audit target correctness result is claimed.** The saved artifacts were not edited.

Closed in the framework:

- `CitedScopeSummary.Summary` composes exact scoping equations and record-width witnesses through
  calls, sequence, embed, branches and all three loop forms. A call uses the selected substituted
  declaration and clears only the ancilla bindings that the real scoper clears.
- `CitedAllocationSummary.Summary` composes actual allocator equations. Its `loopLayout` adapter
  consumes the counting and iteration summaries, without reducing the expanded parent. The
  existing `CitedCallControls.loop_calls` semantic consumer now uses this adapter.
- `CitedCallPacket`, `Checked`, and `Draft` support parameter branches and right-associated
  ascending loops. Branch errors select the actual arm. The right-associated rule reuses the
  existing resource-capsule fold theorem and its full approximation recurrence.
- `CitedCallFrontend.buildWithLayouts` handles retained-call branches and both ascending loops.
  `CitedLoopDraft.catalog` dispatches already-proved layout entries by exact body, bounds, fuel,
  placement, cursors and maps. Missing entries refuse; they never trigger inlining.
- Regression consumers cover repeated allocating calls, symbolic cursor totals, zero-trip missing
  calls, branch-dependent positive errors, and both catalog-driven ascending loop forms. The last
  three have actual compiler/library endpoints and discharged generated conditions.

This supersedes section 10's missing structural branches/ascending loops and missing summary
constructors. It does not supply the modular-multiplication or inverse-QFT family instances.

### Scaling and remaining work

Expanded syntax remains an opaque implementation witness for adequacy. The constructors compose
child proofs instead of invoking the parent inliner, but no end-to-end complexity theorem or
large-hierarchy benchmark has been established. Width expressions, substitution, environment
lookup and condition normalization can still grow; expose family evaluation lemmas and measure
both construction and kernel checking before making a scalability claim.

CainXu's QCLA contains descending calls; Gidney2025 also needs descending and measured-control
families. Reuse `GuardedRegionBackward.Capsule` and `foldDown` through a stronger retained-call
packet. Its private-floor/read-dependency preservation is additional evidence, not a consequence
of an ordinary forward capsule. Scope/allocation summaries for descending loops alone do not
supply quantum correctness. Existing local backward infrastructure is a reuse point, not an
excuse to inline retained calls.

Still required: actual callee families throughout each hierarchy; descending/measured retained
production; tighter error composition against the saved supplied budgets; transport of all
proved parsed source clauses; and the complete resource/cleanliness/outcome obligation bound in
each saved `.qppm`. Approximate source errors and compiler errors must both remain visible.

### Evidence

Aggregate `CitedLayoutContracts`, milestone `cited-layout-contracts`: **4,084 jobs, 147 exports,
none missing or rejected; 2,926 manifest inputs, 760 actual target inputs, zero mismatches.**
All 20 cited core/audit Lean files checked have lines strictly under 100 characters. The build
used the warm workspace, `LEAN_NUM_THREADS=2` and its existing `-M 8000` limit. No comprehensive
peak-memory measurement was taken.

Evidence and pre-edit backups:
`C:/Users/yezhu/.codex/scratch/FormalRV-cited-layouts-20260914/`.
Use `evidence/ReusableCompilation.build.log`, `ReusableCompilation.sources.json` and
`CitedLayoutContracts.validation.json`. No algorithm was reproved, existing theorem statements
were preserved, and no proof escape was introduced. Nothing was committed.


## 12. Continuation: descending retained-call compilation (2026-09-14)

The reusable unguarded descending-call proof gap is closed. **Automatic descending drafting,
measured guard composition and whole-program target specifications remain open.** No saved
`.qppm` artifact or verification marker was changed, and corpus coverage remains 8/10.

- `CitedCallSemantics.DownLayout` captures the actual binder-based ancilla and record layout.
  It does not substitute the ascending ordinal expression. `Runs.forRangeDown` executes
  `List.range n` in reverse, and `Runs.sound` derives adequacy with the existing interpreter.
  The counting/scoping checks remain unconditional, including at zero runtime trips.
- `CitedAllocationSummary.downLayout` assembles that contract from the existing reusable scope
  and allocation summaries. No transitive parent expansion is used to construct it.
- `CitedBackwardPacket.Packet` carries `ApproximateRegionBackward.Capsule`, including the common
  record floor and preservation of earlier private intervals. `Packet.call` transports this
  stronger evidence across the exact selected source/target declarations. `forRangeDown` reuses
  the existing backward fold and `Bounds.down` recurrence; no algorithm is reproved.
- `of_scoped` lifts existing local backward producers. `of_exact_id` reuses the existing identity
  resource-map preservation theorem. `truncatedRz` derives a backward packet from the actual
  positive-error truncation rule. No unit amplification is assumed for general exact packets.
- `Packet.forget` returns the ordinary cited packet, so existing exact/approximate source-spec
  transport remains available without discarding error. `Packet.correct` pins actual compilation,
  synthesis/library resolution and the scoped interpreter, deriving its expansion pin by adequacy.

Consumers:

1. `CitedDownRegression`: symbolic bounded exact frame calls, actual compiler endpoint, exact
   error and zero-trip missing-callee refusal.
2. `CitedDownApproximation`: descending calls with per-iteration positive Rz errors, actual
   compiler/library endpoint and the finite sum obtained from *proved* unit amplification.
3. `CitedDownAllocation`: repeated allocating callees with nonzero pitch; the actual binder
   cursors evaluate to 2*k and the final cursors to 2*n. This is allocation evidence only,
   not a quantum specification of the preparation-only fixture.

### Next integration work

The new packet is deliberately stronger than the ordinary draft/producer certificate. Carry
that stronger evidence through automatic callee-family selection and descending drafting;
`buildWithLayouts` still handles ascending loops only. Do not recover it from a forward capsule.
For retained measured guards, extend with `GuardedRegionBackward.Capsule` and the actual read
stability obligations across iterations. Keep the existing backward framework as the reuse point.

Then register actual Shor modular/QFT and three-audit callee families, discharge real generated
conditions, prove complete approximation budgets, and transport all parsed source clauses into
the saved target obligations. No large-hierarchy construction/kernel scaling measurement has
been made yet. The opaque syntax witnesses and width-expression growth caveat still apply.

### Validated evidence

Aggregate `CitedDownContracts`; milestone `cited-down-contracts`: **4,096 jobs, 169 exports,
none missing or rejected; 2,937 manifest inputs, 772 target inputs, zero mismatches.**
Seven new/touched Lean files were checked for strict under-100-character lines. Existing Shor
and ascending regressions passed after the semantics extension. The build used the warm
workspace with `LEAN_NUM_THREADS=2` and `-M 8000`; sampled own-worker memory stayed below 4 GB,
without a comprehensive peak-memory measurement.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-down-20260914/`.
Use `evidence/ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`CitedDownContracts.validation.json`. Earlier `core.build.log` and `down.build.log` contain
failed development checks; they are not the final validation evidence. No proof escape or
weakened existing statement was introduced. Nothing was committed.

## 13. Continuation: automatic descending retained-call drafting (2026-09-14)

The automatic unguarded descending draft gap from section 12 is closed. Whole-program Shor
and the three audited target specifications remain open; corpus coverage stays 8/10. No saved
`.qppm` or verification marker was changed.

- `CitedBackwardDraft.Draft` carries the stronger backward packet through generated conditions.
  Its call rule selects the exact substituted declarations; its descending rule preserves the
  common record floor, offset and actual binder-based layout. The Rz leaf retains positive error.
- `CitedBackwardFrontend` dispatches typed body certificates and exact-key layout catalogs.
  Missing bodies/layouts refuse. Descending drafting never obtains backward preservation from
  an ordinary forward certificate.
- `CitedBackwardLocal` reuses the existing allocating backward producer for call-free local
  regions at zero offset. Source and target call-free checks precede the old producer. Empty
  measured guards are a generated condition, not an assumption about arbitrary callees.
- `Generated.correct`, `exact_source` and `approximate_source` connect actual compilation and
  library resolution to existing source-spec transport. Source error, compiler error and the
  applicable amplification/reset factors remain in the obligations.
- `qppm_discharge_conditions` recognizes the new draft condition wrapper.

Consumers: `CitedDownDraftRegression` automatically drafts symbolic descending phase calls,
discharges conditions, proves the actual compiler endpoint and finite error sum, and checks
missing-body/layout refusal. `CitedBackwardLocalRegression` cites an allocating Hadamard body
through the existing producer: its record interval is 5..14, its error is zero, and a retained
call cannot enter the local fallback. No Hadamard or other algorithm proof was reconstructed.

### Next integration work

Register the actual Shor modular/QFT and audit callee families. The backward retained-call
frontend still needs mixed structural rules (sequence, embedding, branches) and measured guard
composition with genuine read-stability evidence. Its local call-free fallback does not fill
these retained-call cases. Then discharge actual program conditions, prove full supplied
approximation budgets, and bind all parsed source clauses to saved target obligations.
Large-hierarchy scaling and width-expression growth remain unmeasured; small framework
regressions are not evidence that the 26,507-node Shor hierarchy has been handled.

### Validated evidence

Aggregate `CitedDownDraftContracts`; milestone `cited-down-draft-contracts`: **4,124 jobs,
201 exports, none missing or rejected; 2,962 manifest inputs, 800 target inputs, zero
mismatches.** Seven new/touched Lean files have lines strictly under 100 characters.
The warm build used `LEAN_NUM_THREADS=2` and the existing `-M 8000` limit.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-down-draft-20260914/`.
Use `evidence/ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`CitedDownDraftContracts.validation.json`. Other development logs are not the final evidence.
The reusable guide is `FormalRV/QParamSpecPPM/CitedCompilation.md`. No proof escape or weakened
existing statement was introduced. Nothing was committed.


## 14. Continuation: actual Shor inverse-QFT compiler endpoint (2026-09-14)

The actual `qftInv` body now has discharged generated conditions and a checked compiler
endpoint, including its controlled rotations, nested loops, Hadamards and `swapW` reversal.
This is a concrete callee integration milestone. Whole-program Shor and all three audited
saved target specifications remain open; corpus coverage stays 8/10. No `.qppm` or verification
marker was changed. The bounded QFT route still uses existing scoped expansion of `swapW`;
it does not establish retained-call scaling for the large modular-multiplication hierarchy.

### What is proved

- `ShorQftClosure.gadget` reads the actual ctrl-eliminated Shor declaration. `body_pin` fixes
  its syntax; `generated` is the actual production frontend result, not a hand-written circuit.
- `conditions` needs data bound `base + n <= D`, ancilla capacity
  `D + 3*n + 9*(n/2) <= R`, record capacity `R + 9*n + 27*(n/2) <= M`, and `M < dim`.
  Ancilla cursor syntax and the exact record count are separately kernel checked.
- `compiler_correct` derives the actual source execution, resolved target interpretation and
  approximate lowering from `ProductionFrontend.Generated.correct`. Its error is the actual
  generated `Bounds.error`; no parent lowering or target semantics is assumed.
- `ControlledRzTruncation` reuses the existing controlled-Rz matrix estimates. The channel error
  is `2*pi/2^k`, with unit amplification, arbitrary spectators and no new records. The shared
  checked producer, draft and frontend now use this rule for a controlled rotation whose
  resolved output normalizes to `nop`.
- The actual inner phase ladder has discharged conditions, a compiler endpoint and a finite
  sum of those positive errors. `ShorQftBudget` bounds each rung and ladder by its three printed
  synthesis allowances using the explicitly supplied `TruncationBudget.values` array.

### Concrete traps and proof engineering

1. A generated draft did not imply satisfiable conditions: the old exact-run backend refuses
   the symbolic controlled-Rz rung. `rung_exact_backend_refused` pins that fact. The new rule
   carries positive error rather than pretending the rung is an exact accepted primitive.
2. Resolution preserves `.app .nop (.app .nop .nop)`, not literal `nop`. Selection uses existing
   proved allocation normalization; `finishDraft` still certifies the actual resolved syntax.
3. For heavily reduced Boolean decisions, extracting the exact proposition and decision
   instance was insufficient: elaborator unification still refused the equivalent expression.
   `qppm_decide_true` now falls back to a synchronously kernel-checked auxiliary implication.
   It does not resynthesize a decision instance or use native evaluation.
4. Keep explicit `0 + k` and `0 + expression` when constructing kernel conversion witnesses.
   These require arithmetic rewriting; they are not definitionally the shortened expression.
   Likewise, align `Nat.le` and the successor form before converting a reduced strict bound.
5. Ordinary application of the full conditions theorem timed out even with explicit arguments.
   `qppm_qft_endpoint` assembles exactly that theorem application, library proof and existing
   compiler theorem as expressions, closes all free variables (including proof hypotheses),
   and checks the resulting auxiliary lemma synchronously in the kernel. Both final exports
   pass the normal axiom gate. This local assembly helper is not an assumed semantic rule.

### Next mathematical and integration work

The full QFT generated error is NOT yet bounded by the saved synthesis budget. The local
ladder allowance comparison does not account for intervening allocating H/swap channels.
Existing exact-run amplification summaries are conservative; exactness alone does not make
those factors one. Prove appropriate tighter estimates for the actual channels/capsules before
trying to close the full printed-budget obligation. Do not silently replace the current factors.

Then register the actual retained callee families, handle the modular hierarchy without its
26,507-node expansion, and mechanically transport parsed source quantum/outcome clauses into
human-reviewable saved QParamSpecPPM obligations. The three audits still require those concrete
instances and their complete approximation budgets. No quantum algorithm was reproved here.

### Validated evidence

Aggregate `ShorQftContracts`; milestone `shor-qft-contracts`: **4,128 jobs, 243 exports,
none missing or rejected; 2,985 manifest inputs, 804 target inputs, zero mismatches.**
New Lean files and added lines in existing Lean files are strictly under 100 characters.
Build: warm workspace, `LEAN_NUM_THREADS=2`, existing `-M 8000` limit. Sampled QFT workers
stayed below 4 GB; this was not a comprehensive peak-memory measurement.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-qft-20260915/`.
Use `evidence/ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorQftContracts.validation.json`. Development `qft.debug.log` contains failed attempts and
is not final validation evidence. No proof escape, custom axiom or weakened existing statement
was introduced. Nothing was committed.

## 15. Continuation: full inverse-QFT printed budget closed (2026-09-14)

**The full generated QFT budget gap in section 14 is closed. Whole-program Shor and the
three audited saved target specifications remain open; corpus coverage stays 8/10.**

### Reusable channel and producer refinement

`ResourceContraction.lean` proves that the actual recorded measurement channel is CNOT
conjugation after computational-basis dephasing. Both operations contract the operator norm,
under explicit in-range and distinct-wire conditions. This yields norm and Lipschitz bounds
of one for the actual quarter-rotation junk channel. It does not claim arbitrary resets
contract. The proof applies to arbitrary matrices and spectators.

`ContractiveHRegion.of_exact` refines an existing exact capsule using proved source and junk
bounds. Its target bound follows on the existing clean-input pool from exact lowering; no
global target contraction is assumed. The actual allocating H region is an instance.
`CliffordRunContraction` proves the corresponding primitive-list bounds and source-run bound.
`CliffordRunPacket.produce` reuses the existing checked packet and layout to construct a packet
with zero error and unit amplification.

`ProductionDraft.boundedRun` automatically selects this refinement when all post-merge
primitive rotation depths are at most two. The production frontend now uses that selection.
The original source/backend/layout checks remain. Surviving T injection retains the existing
conservative route. Guarded and backward producers retain their own proved summaries.
No caller-supplied channel equation, source specification or target semantics is admitted.

### Actual generated QFT and printed budget

`ShorQftError.bounds_shape` checks the actual full generated bounds, including allocating H
cells and swap reversal. `full_error` reduces them to the finite sum of dropped controlled-Rz
errors. `budget_value` evaluates the actual printed `ShorClauseTransfer.synthesisBudget` with
the explicit `TruncationBudget.values` array; `budget_supplied`, `budget_real` and
`budget_nonnegative` establish its input and scalar obligations. `full_fits_budget` proves
the comparison. `compiler_with_budget` carries that evaluated printed budget in the actual
compiler endpoint, with the existing physical resource conditions. No algorithm is reproved.

The bounded QFT route still scopes the swap body. It does not establish scalability of the
large retained modular hierarchy. Next: register and consume those actual callee families,
close the remaining full-program/non-Clifford error composition, then transport the parsed
source quantum/outcome specifications into human-reviewable saved QParamSpecPPM obligations.
The three audits need their actual instances and complete budgets. Preserve incoming source
approximation and reset factors. No `.qppm` or verify marker changed in this milestone.

### Evaluator traps

1. Annotate mapped/folded indices explicitly as `(i : Nat)` before casting to complex values;
   otherwise elaboration can infer a complex binder and coerce the whole list.
2. Parenthesize real-to-complex summands as `((3 * error k : Real) : Complex)` inside lambdas.
3. For symbolic fuel, use `evalF_var_any` before reducing the supplied variable lookup.
4. Use `evalF_sum_any` and a Nat-indexed list-sum bridge, rather than unfolding the evaluator.

### Validated evidence

`ShorQftBudgetContracts`: **4,138 jobs, 0 errors**. Milestone
`shor-qft-budget-contracts`: **270 exports, none missing or rejected**, with 2,992 manifest
inputs and 814 target inputs. No private-workspace or target-dependency mismatches occurred.
One unrelated main-checkout mismatch, `FormalRV/QParamSpecSys/SharedSource.lean`, was left
alone; it is not a dependency of this target. The validator reports success.

All six new Lean files and added lines in the three edited existing Lean files are strictly
under 100 characters. The warm build used two threads and the existing 8 GB limit. Sampled
workers stayed below 4 GB; this is not a comprehensive peak-memory measurement.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-qft-contraction-20260915/`.
Final evidence is `evidence/ReusableCompilation.build.log`, `ReusableCompilation.sources.json`
and `ShorQftBudgetContracts.validation.json`. Development `qft.error.log` is not final evidence.
No proof escape, custom axiom or weakened existing statement was introduced. Nothing committed.

## 16. Controlled leaf compiler contracts (2026-09-14)

**All six call-free controlled declarations now have actual compiler endpoints. This closes
the leaf frontier, not the retained modular hierarchy or whole-program Shor. Coverage stays
8/10; no saved `.qppm` or verify marker changed.**

`ShorHierarchy` checks the actual resolved environment: 21 controlled declarations, exactly
six call-free leaves, and every direct child present. The six names are `!ctl!qubitSwap`,
`!ctl!MAJ`, `!ctl!UMA`, `!ctl!MAJinv`, `!ctl!prepConst`, and `!ctl!prepMasked`.
These census facts are syntax evidence, not extra quantum specifications.

`ShorControlledSwap`, `ShorControlledCarry`, and `ShorControlledPrep` derive the actual retained
call compiler endpoints from the existing producers and library correctness. Each proves zero
local compilation error with explicit wire separation, resource-space and dimension hypotheses.
Swap allocates 61 ancillas and 183 private records; each carry leaf allocates 103 and 309.
The preparation conditions cover symbolic trip counts and parameter branches. Their physical
hypotheses reserve 3/21 ancillas and 9/63 records per trip for constant/masked preparation.
The hypotheses separate control/flag wires from the addressed data interval; they are sufficient
conditions, not a proof that every caller or every input admitted by the source spec satisfies
them. No quantum algorithm was reproved.

`ShorCarryBackward.certificate` additionally proves actual past-record preservation for all
three carry leaves using the existing backward local producer. Forward exactness alone does
not supply this property. These are ready for the next caller-instantiation step.

### Reuse and proof reduction

The ordinary `qppm_discharge_conditions` now recursively splits nested Boolean conjunctions
and compound decisions. This closes the merged swap/carry checks and passes existing QFT and
cited-call regressions. It does not solve the preparation-loop reduction cost by itself.

For preparation, `ShorControlledPrepDraft` pins compact named declarations to the actual
source/resolved lookup results and checks identity substitution. The final conditions proof
uses the EXISTING `qppm_solve_closed`, from `ClosedProductionConditions.lean`, which splits
conditions with kernel reduction and caches syntax before simplifying scalar bounds. Both
preparation kinds passed together in 23 seconds, with a sampled worker peak below 2.6 GiB.
No new lazy condition solver is retained. Search this existing infrastructure before adding
another reducer: eager whole-condition reduction, even on the compact declarations, timed out
at eight million heartbeats. Splitting with elaborator `apply`/`intro` also timed out.

### Exact boundary and next milestone

The new leaf instances use formal-variable arguments, zero initial scope/record cursor and
zero data offset, with symbolic physical indices and dimensions. They are not yet general
`Bodies` families at arbitrary caller entry states. Next: instantiate/register those families
and the ascending/descending layouts for actual retained parents, then compose the hierarchy.
Preserve the proved backward record property at descending boundaries.

Zero local error does NOT prove unit amplification. Non-Clifford/T-injection summaries still
use conservative factors; composition before the QFT must retain these until tighter bounds
are proved. Whole-program error comparison, source quantum/outcome transport, and the saved
human-reviewable QParamSpecPPM obligations for Shor and the three audits remain open. Preserve
incoming source approximation; do not advertise the closed QFT budget as the whole budget.

### Evidence and traps

`ShorControlledContracts`: **4,158 jobs, 0 errors**. Milestone `shor-controlled-contracts`:
**301 exports, none missing or rejected**, 3,009 manifest inputs and 834 target inputs.
The validator reports success with **no source mismatches**. All eight new Lean files and
the added tactic lines are strictly under 100 characters. No proof escape or custom axiom
was introduced, no existing statement weakened, and nothing committed.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-hierarchy-20260915/`.
Final evidence is `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorControlledContracts.validation.json`.
`prep-closed.log` records the preparation condition proof. Development logs with failures
are retained separately and are not final evidence.

Memory trap: the initial unsplit attempt reached a sampled 27.47 GiB and was immediately
stopped; the existing Lean memory option did not enforce the intended process limit. Later
attempts used the task-local `build.ps1` watchdog, tracking only its own descendant workers
and stopping above 8 GiB. Sampling overshot to roughly 9 GiB in failed experiments. The final
successful aggregate's sampled peak was below 2.4 GiB, and no watchdog stop occurred.

Proof-marker trap: failed heartbeat-limited builds sometimes printed an ACCEPTS line for the
failing declaration with an empty axiom list. That line does not override the failed build.
Require successful aggregate completion AND milestone validation; do not count isolated
acceptance text. No claim about the underlying cause is established here.

## 17. First retained controlled parent: register reversal (2026-09-15)

`ShorSwapLoopCompiler` extends the controlled leaf work to the actual retained
`!ctl!revRegSwap` call. Its body is a symbolic loop of retained `!ctl!qubitSwap` calls.
`body_pin` checks the source declaration. The parent call uses the actual source and resolved
target lookups, formal arguments and compiler/library result. The endpoint states zero local
compilation error under explicit physical admission: two disjoint length-n register intervals,
a control outside both, D + 61*n <= R, R + 183*n <= M, and M < dim. Zero trips are included.
Existing quantum producers are reused; no register-swap algorithm is reproved.

`ShorSwapLoopDraft` scopes only the local swap leaf, at a symbolic ancilla position. The loop
layout consumes its count/inside summaries and the allocator witness. The loop body is drafted
at the symbolic iteration cursor, and its final scope and record cursor are proved equal to
the layout's endpoints. The parent is composed with the existing retained-call rule. No
whole-parent or modular-tree inlining is used to obtain a compiler correctness premise.

### Shared assembly interface

`CitedLoopAssemblyProof.lean` adds `assembleChecked`, consuming the two proved cursor
equalities. `assemble_eq_some_checked` proves that it returns exactly the draft accepted by
the existing optional assembler; `assemble_isSome` also exposes acceptance alone. Both source
loop associations are covered. All original layout and semantic conditions remain in the
resulting draft. This keeps a directly reducible draft when symbolic structural comparisons
do not themselves reduce to Boolean literals. The Shor instance uses this shared constructor.

Trap: reflexivity did not prove the optional assembler's `isSome` test on the symbolic layout,
although separate kernel checks proved BOTH cursor equalities. Do not infer a layout mismatch
from that failed computation. Prove the equations and use the assembly interface. Also keep
large allocation results in named definitions: the current `qppm_kernel_rfl` helper failed
while abstracting a local let-bound allocation result. No helper-internals fix is claimed.

### Remaining boundary

This closes one parent above the six controlled leaves. It does not close all 21 controlled
declarations. The instance has formal parent arguments, zero initial scope/cursor/offset and
symbolic register sizes/locations. Arbitrary parent-call entry-state families and the rest of
the modular hierarchy, including descending carry chains, remain to be registered/composed.
Next use this loop pattern for `!ctl!swapAccMult` and the checked backward carry pattern for
`!ctl!majChainInv`/`!ctl!umaChainRev`, then compose the enclosing arithmetic declarations.
Consolidate repeated caller patterns rather than copying expanded bodies.

The zero local error is not a unit-amplification theorem. Preserve the existing non-Clifford
factors and incoming source approximation when composing toward the full QFT/program budget.
Whole-program Shor and the three audited saved QParamSpecPPM statements remain open. No `.qppm`
or verify marker changed; corpus coverage remains 8/10. Nothing committed.

### Validated evidence

`ShorParentContracts`: **4,163 jobs, 0 errors**. Milestone `shor-parent-contracts`:
**317 exports, none missing or rejected**, 3,014 manifest inputs and 839 target inputs.
The validator reports success with no source mismatches. The final loop-condition module
built in 42 seconds; the final aggregate's sampled worker peak was below 3.1 GiB, with no
memory-watchdog stops. Five new Lean files have all lines strictly under 100 characters.
No proof escape, custom axiom or weakened existing statement was introduced.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-parents-20260915/`.
Final evidence is `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorParentContracts.validation.json`.
`direct-loop.log` is a successful earlier direct-constructor experiment, not the final
shared-adapter build. Other development logs include failures; `superseded-assembly.log`
was deliberately cancelled after its implementation was superseded. None counts as final
validation. The task-local watchdog touches only descendants of its own Lake process.

## 18. Retained carry parents and composable backward drafts (2026-09-15)

Three more actual controlled parents have compiler endpoints: `!ctl!majChainInv`,
`!ctl!umaChainRev`, and `!ctl!swapAccMult`. Together with section 17, this is four parents
above the six controlled leaves, not closure of all 21 controlled declarations.

`ShorCarryChainDraft` shares one construction for both descending parents. Each loop retains
its selected carry call and uses the stronger backward producer, with a common record floor.
The local leaf consumes 103 preparation sites and 309 records per trip. The physical hypotheses
require the data interval below D, separate control/scratch wires outside it, D + 103*n <= R,
R + 309*n <= M, and M < dim. The actual parent lookups, substitutions and compiler/library
results are pinned. `ShorAccSwapCompiler` similarly closes the actual strided accumulator swap,
with 61 preparation sites and 183 records per trip. Zero trips are included under the stated
hypotheses. All three prove zero local compilation error, retaining their amplification factors.

### Framework gaps closed

- `CitedCallProducer.Checked.backward` consumes a proved `CitedBackwardPacket.Packet`.
  `produce` uses its existing `forget` theorem. `CitedCallDraft.ofBackward` preserves conditions,
  intervals and every quantitative bound, enabling forward composition after descending code.
- `CitedInteropRegression` composes a retained descending approximate loop with an X gate.
  Its actual compiler endpoint retains the error sum, and a separate theorem proves positive
  error for one iteration. This checks that the adapter does not silently erase approximation.
- `CitedBackwardDraft.runAt` reuses `ScopedCheckedRunBackward.packet` at arbitrary data offsets
  and private entry positions. It generates scalar floor admission; it assumes no quantum
  preservation theorem. The actual target scoping equality remains mandatory.
- `CitedBackwardLocal.build` now handles nonzero offsets through this local run route, gated by
  call-free/coherent source syntax, backend support, and exact scoped-output comparison.
  `CitedShiftedBackwardRegression` proves admission with arbitrary data/ancilla/record expressions,
  then checks automatic shifted drafting, actual record consumption, target mismatch refusal,
  and the compiler endpoint of an embedded allocating H run.

Two compiler-shape traps caught during integration: a trailing no-op is removed by `appS`, so
a manually retained `.app target .nop` is not the compiler result. Also, an enclosing embed
advances the raw resource-base expression even when its value is zero. Take the child target
from the actual enclosing compiler output; a separately compiled child can have different raw
syntax. Neither observation justifies changing semantics or weakening a target pin.

### Evidence and remaining boundary

`ShorChainContracts`: **4,174 jobs, 0 errors**. Milestone `shor-chain-contracts` validates
**364 exports, none missing or rejected**, 3,025 manifest inputs and 850 target inputs, with
no mismatches. The final aggregate's sampled worker peak was below 3.7 GiB; no watchdog stops.
Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-chains-20260915/evidence/`, specifically
`ReusableCompilation.build.log`, its `.memory.json`, `ReusableCompilation.sources.json`, and
`ShorChainContracts.validation.json`. `shifted4.log` is an earlier successful focused check.
Other development logs include failed elaborations and do not count as final validation.

Parent instances still have formal arguments and zero root entry positions. Reusable actual
callee families at caller positions, the ascending carry chain and enclosing modular hierarchy,
full-program error budgets, and the saved Shor/three-audit target specifications remain open.
The next continuation is testing `ShorCarryFamilyDraft`/`ShorCarryFamilyConditions`; those are
not part of this validated milestone. No algorithm was reproved, no existing statement weakened,
and no `.qppm` or verification marker changed. Whole-program coverage stays 8/10. Nothing committed.

## 19. Controlled carry families at caller positions (2026-09-15)

The section 18 continuation passed. `ShorCarryFamilyDraft` reuses `runAt` and the existing call
rule for all three actual controlled carry leaves: `!ctl!MAJ`, `!ctl!UMA`, `!ctl!MAJinv`.
The family ranges over arbitrary data-offset, preparation-site and record-cursor expressions,
arbitrary dimension/capacities, and arbitrary caller environments. It reads the selected actual
source/resolved target declarations and scopes only that leaf. The source body is neither copied
nor reproved. The corresponding conditions theorem discharges all generated obligations from
the five data-wire bounds, their pairwise separation, D + site.eval + 103 <= R,
R + record.eval + 309 <= M, and M < dim.

Scope limits: the call's argument syntax remains the five formal variables from
`ShorControlledCarry.args`; source/target fuels remain 16/128; incoming maps are empty.
This is a caller-position family, not yet a general substitution/fuel/map transport rule.
It does not by itself compose the ascending chain, adder or modular-multiplication hierarchy.
Zero local error retains all existing amplification factors. No full-program budget is inferred.

Next work should use these shared constructors to compose the actual ascending carry chain and
the adder, while supplying the actual argument substitutions and entry-state layout witnesses.
Do not clone whole expanded bodies. `runAt` avoids the old local frontend's symbolic output
comparison, but loop layouts still require actual allocator witnesses. Generalizing a local
run's position does not establish a layout or a complete parent-call family automatically.
The higher modular hierarchy, saved Shor target specification and all three paper-audit target
specifications remain open; the full compiler/source approximation errors must still be retained.

`ShorCallerContracts`: **4,177 jobs, 0 errors**. Milestone `shor-caller-contracts`:
**368 exports, none missing or rejected**, 3,028 manifest inputs and 853 target inputs,
with no mismatches. The new draft built in 66 seconds and conditions in 53 seconds.
Sampled worker peak was below 2.7 GiB; no watchdog stops. All added Lean lines are under 100
characters. No proof escape, custom axiom, algorithm reproof or weakened existing statement.

Final evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-callers-20260915/evidence/`:
`ReusableCompilation.build.log`, its `.memory.json`, `ReusableCompilation.sources.json`, and
`ShorCallerContracts.validation.json`. Section 18's evidence remains the preceding validated
aggregate. The task-local watchdogs track only their own Lake descendants. No saved `.qppm`
or verify marker changed, coverage stays 8/10, and nothing was committed.

## 20. Ascending majority chain and shared allocation witnesses (2026-09-15)

`ShorMajorityChainDraft` constructs the actual head-first `!ctl!majChain` body and retains
its `!ctl!MAJ` leaf calls. The body pin reads the actual controlled source environment; the
compiler endpoint reads the actual resolved target environment. Its conditions theorem handles
symbolic trip counts, the carry interval below D, control/scratch separation, D + 103*n <= R,
R + 309*n <= M, and M < dim. `exit_cursors` exposes both exact syntactic exit expressions:
(n - 0)*103 preparation sites and 0 + (n - 0)*recordPitch records. `record_pitch_value`
proves that this actual recordPitch expression evaluates to 309. Zero local compilation error keeps
the existing amplification factors; no whole-program error allowance is inferred.

The shared `CitedAllocationSummary.run` constructor is the infrastructure addition. It obtains
an allocation witness for arbitrary placement, site, record cursor and supported compact run
from `ScopedRunAllocation.allocated`, keeping the actual allocator equation and an explicit
exit cursor. The environment/dimension used to extract that equation are irrelevant to it.
This is a syntactic allocation theorem, not an assumed semantic or physical contract. The
majority consumer separately proves the actual scoped leaf equals that compact-run target,
then uses the existing loop layout and assembly checks. No expanded algorithm body is copied.

The next composition is the actual controlled adder: its descending UMA chain must be built
at the ascending chain's exit site and record expressions. The prior descending parent theorem
starts at zero and cannot simply be reused as the second stage. Generalize that construction
using the shared allocation witness and `CitedBackwardDraft.runAt`, with actual cell-argument
substitution, proper fuels and loop-binder hygiene. Then use `CitedCallDraft.ofBackward` and
sequence composition. Do not infer parent-position transport from the existing leaf family.

The retained-parent frontier becomes five above the six controlled leaves. The adder, higher
modular hierarchy, full-program source/compiler error budgets and saved Shor/three-audit target
specifications remain open. Whole-program coverage remains 8/10. No saved `.qppm` or verify
marker changed, no algorithm was reproved, and nothing was committed.

Cursor trap caught by the kernel: `mWidth` preserves nested additions, so the record pitch
is not definitionally the literal 309 even though its value is 309. Keep the actual expression
in syntactic cursor equalities and prove its evaluation separately. The failed literal-pitch
claim in `exit-cursors-failed.log` was rejected and is not validation evidence.

Final validation: `ShorMajorityContracts` **4,182 jobs, 0 errors**;
`shor-majority-contracts` **385 exports, none missing or rejected**, 3,033 manifest inputs,
858 target inputs, no mismatches. Final sampled worker peak below 3.1 GiB; no watchdog stops.
All five new Lean files have lines strictly under 100 characters and no proof escapes.
Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-majority-20260915/`.
Final evidence is `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorMajorityContracts.validation.json`.
`direct-allocation.build.log` is an earlier successful implementation, not final-source evidence.
`exit-cursors-failed.log` records the rejected literal-pitch claim. No running build remains.

## 21. Actual controlled adder composition (2026-09-15)

`ShorAdderTail` builds the descending UMA parent at the exact site and record expressions
left by `ShorMajorityChain.called`. It reuses `ShorCarryChain.summary` and the new shared
allocation witness, then the existing backward frontend, loop and retained-call constructors.
The concrete entry expressions mention n, not the loop binder k; their hygiene is kernel-checked.
The tail's starting record floor is R + entryRecord.eval, preserving the entire earlier prefix.

`ShorAdderCompiler` composes the majority parent with the backward tail through `ofBackward`
and `seq`, then wraps the result with the actual `!ctl!adder` call rule. Its body pin reads the
controlled source environment; target lookup, compilation and resolved-library pins are actual
production results. No parent is inlined into a whole expanded algorithm. The admission theorem
uses the earlier majority theorem, the tail theorem, and an explicit shared record-boundary
proof. The scalar conditions require the carry interval below D, separate control/scratch wires
outside that interval, D + 206*n <= R, R + 618*n <= M, and M < dim.

This endpoint has source/target fuels 20/130: two levels are added by sequence and parent call.
`CitedCompilerCorrectness.correct` accepts those explicit fuels directly. The context's default
128 is unchanged; this is not a claim about a saved artifact's default-fuel verification.
Arguments remain the formal n/base/control/scratch expressions, root entries are zero, and maps
are empty. General parent caller-position/argument/fuel transport remains open. Zero local
compilation error preserves all quantitative bounds and does not imply unit amplification.

The first aggregate attempt left the record-boundary proof unfinished after scalar normalization.
The residual width expressions are definitionally equal, and `qppm_kernel_rfl` closes that step.
`boundary-first.log` records that failed development attempt and is not final evidence.

Next: the actual `condAdd` is `prepMasked; adder; prepMasked`, with bits substituted for n.
Use an explicit parent family or proved transport for that substitution and the nonzero entry
positions; do not reuse this zero-entry formal-argument endpoint unchecked. Higher modular
arithmetic, full source/compiler error budgets and saved Shor/three-audit target specs remain
open. The parent frontier is now six above six controlled leaves; whole-program coverage stays
8/10. No saved `.qppm`, verify marker or source algorithm proof changed. Nothing committed.

Final validation: `ShorAdderContracts` **4,186 jobs, 0 errors**; milestone
`shor-adder-contracts` **400 exports, none missing or rejected**, 3,037 manifest inputs,
862 target inputs and no mismatches. Final sampled worker peak below 3.8 GiB, no watchdog stops.
All four new Lean files have lines strictly under 100 characters and no proof escapes.
Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-adder-20260915/`.
Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorAdderContracts.validation.json`.
`tail.log` is the earlier successful focused check. No build remains running.

## 22. Symbolic carry-loop families and conditional-addition caller (2026-09-15)

`ShorCarryLoopFamily` reuses the actual three controlled carry leaves with the loop-cell
arguments, at arbitrary preparation-site and record expressions. Its ascending MAJ and descending
carry constructors accept arbitrary trip-bound expressions and require the existing loop-binder
hygiene check. Data offset is zero; cell arguments retain base/k/control/scratch syntax; maps are
empty and local/loop fuels remain 16/126 and 17/127. All physical, invariance and past-record
preservation conditions remain generated obligations. This is not an unchecked parent transport.

`CitedCallBodyTransport` supplies forward and backward `callWithBodies` and
`callWithEntryBodies`. They carry explicit body equalities, and optionally exact entry-scope and
record-cursor equalities, into the existing call rules. Nothing changes the conditions, error or
amplification summaries. The caller checks these equalities with `qppm_kernel_rfl`.

Performance evidence: automatic conversion timed out at 3,000,000 heartbeats when the generic
loop's reconstructed empty maps were matched against preparation-draft projections. Body pins
alone did not fix entry conversion. Both entry and body pins did: the renamed adder constructors
built in 59 seconds. Its physical conditions then built in 163 seconds. Failed development logs
`middle-defeq-timeout.log`, `middle-transport.log`, and `middle-entry.log` are not final evidence.
The first prefix attempt also used Lean's reserved word `prefix` as an identifier; it was renamed
`prepFirst`. A verifier message after a parse failure is not successful validation.

The concrete caller uses the actual `prepMasked` exit positions, substitutes bits for n in the
actual retained carry-parent and adder calls, then constructs the final preparation at the adder
exit. No loop body is copied from an expanded parent. The `.prog` parser builds the three-statement
body right-associatively, so assembly uses prepare followed by (adder followed by prepare).

The next caller is concrete: `condSub(bits, base, N, flag)` calls
`condAdd(bits, base, 2^bits - N, flag)`. A proof must instantiate that constant expression in the
preparation bodies; do not treat a formal-cst endpoint as general substitution transport.
`compareConst` and `ctrlCompare` sandwich the majority/inverse-majority chains around a carry
copy and preparation/unpreparation. The new descending family already supports the actual MAJinv
leaf, but their preparation arguments and caller entry states still require checked instances.

The concrete final preparation passed with its accumulated caller positions; its module took
541 seconds in the first full aggregate. This is a measured performance cost, not a failed proof
or permission blocker. Future optimization should pin compact exit-cursor expressions before
feeding the local frontend, retaining exact stored widths rather than replacing them with their
numerical values. Do not rerun the slow module without a relevant source change.

Composition performance trap: even importing the already-proved `middle_conditions` into a
local `have` triggered a 3,000,000-heartbeat weak-head-normalization timeout. Explicit call
syntax checks, a proposition-shape equality, precomputed arithmetic bounds, and a 12,000,000
heartbeat experiment did not fix it. Checkpoints in `parent-trace2.log` locate the failure after
`hfirst` and before `hmiddle`, even with all arithmetic facts already supplied. Do not attribute
that failure solely to omega scanning the earlier predicate.

The successful fix is `attribute [local irreducible] prepFirst middle prepLast` after the
kernel-checked `draft_conditions` equality. This preserves the definitions and lets composition
reuse their proved predicates without unfolding them during elaboration. Kernel reduction still
checks the explicit syntax and record-boundary obligations. The opaque-interface experiment
passed the entire 4,195-job aggregate; `parent-opaque-trace-success.log` records it. The final
source removes those checkpoints and restores the ordinary 3,000,000-heartbeat budget.

Final validation: `ShorCondAddContracts` **4,195 jobs, 0 errors**; milestone
`shor-cond-add-contracts` **428 exports, none missing or rejected**; 3,077 manifest inputs,
871 target inputs, no mismatches or unrecorded dependencies. Final compiler module: 115 seconds.
Final sampled worker peak below 3.7 GiB; no watchdog stops. Nine new Lean files have all lines
strictly under 100 characters and no proof escapes. Two redundant fallback `all_goals omega`
lines emit no-op linter warnings because the preceding boundary solver already closes the goals.

`ShorCondAdd.compiler_correct` now closes the actual controlled conditional-addition call with
source/target fuels 23/133. Its conditions include data/flag/control/scratch separation,
D + 248*bits <= R, R + 744*bits <= M, and M < dim. It invokes existing compiler correctness
with the resolved gadget library and the fully checked composed draft. It proves zero local
compilation error while preserving the quantitative framework. Formal arguments, empty maps,
and root entries remain fixed; the internal stages use their actual shifted exit positions.

Frontier: six controlled leaves and seven controlled parents. Whole-program coverage remains
8/10. No saved `.qppm`, verify marker, or source algorithm proof changed. Full Shor, GE2021,
Gidney2025 and CainXu2026 target specifications and their whole-program approximation budgets
remain open. Nothing committed. No build remains running.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-carry-parents-20260915/`.
Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorCondAddContracts.validation.json`.

## 23. Conditional subtraction through exact entry transport (2026-09-15)

`CitedDraftEntry.atEntry` transports a draft only across proved equality of its source scope
and record cursor. It leaves the source/target programs, environment, fuel and all output
summaries intact. `atEntry_conditions` exposes preservation of the original admission predicate.

`ShorCondSubStages` uses the actual `2^bits - N` expression in controlled masked preparation.
The adder stage reuses `ShorCondAdd.middle` via two kernel-checked entry equalities. No copy of
the carry-loop proof is needed. The focused stages aggregate passed 4,197 jobs with zero errors;
`stages.log` records that limited checkpoint. It does not certify the enclosing subtraction.

The caller environment binds N, not cst. Its preparation proofs must therefore use the actual
substituted expression, and its carry-stage admission must be checked in that environment.
A numerical cst parameter in the previous theorem is not a syntax-substitution theorem.

Next larger caller: `cAddModN` uses conditional addition, `compareConst`, conditional subtraction
and `ctrlCompare`. The two comparison bodies each contain preparation, majority, a carry-to-flag
CX, inverse-majority, and preparation. `compareConst` uses `prepConst(2^bits-N)`;
`ctrlCompare` uses `prepMasked(2^bits-cst, ctrl)`. The latter's preparation-control argument is
ctrl, while its carry-copy destination is flag; do not conflate those roles. Reuse the symbolic
MAJ/MAJinv families and explicit entry transport, checking the actual controlled CX leaf and
both preparation instances. Closing these parent calls still leaves their higher callers'
argument and entry instantiations to check.

The complement-constant initial/carry admission module passed in 144 seconds. The final
preparation and its conditions passed in 653 seconds. These are actual substituted bodies;
no approximation allowance or physical condition was dropped. The final preparation remains
the dominant measured verification cost, even though its carry predecessor is reused.

Final validation: `ShorCondSubContracts` **4,201 jobs, 0 errors**; milestone
`shor-cond-sub-contracts` **445 exports, none missing or rejected**; 3,093 manifest inputs,
877 target inputs, no mismatches. The enclosing compiler module built in 168 seconds.
Final sampled worker peak below 3.7 GiB; no watchdog stops. All six new Lean files have lines
strictly under 100 characters and no proof escapes. Both the focused and full builds passed
on their first attempt in this continuation.

`ShorCondSub.compiler_correct` certifies the actual retained `!ctl!condSub` call, using explicit
source/target fuels 24/134 and the actual controlled source and resolved target environments.
The child `!ctl!condAdd` is instantiated with `2^bits-N`, with both body equalities checked by
the kernel. Physical conditions include D + 248*bits <= R, R + 744*bits <= M, M < dim and
separation of data, flag, control and scratch as stated in the theorem. Compilation error is
zero for this parent; the existing quantitative framework and amplification summaries remain.
No algorithm specification is inferred solely from that zero local compilation error.

The frontier is six controlled leaves and eight controlled parents. Whole-program coverage
remains 8/10. Full Shor and GE2021/Gidney2025/CainXu2026 saved target specifications, higher
caller instantiations and complete approximation budgets remain open. No `.qppm`, verify marker
or source algorithm proof changed. Nothing committed. No build remains running.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-condsub-20260915/`.
Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorCondSubContracts.validation.json`.

## 24. Checked carry capacity and constant-comparison assembly (2026-09-15)

The five right-associated comparison statements place the early majority call two recursion
levels above the earlier carry-family instance. `ShorCarryCapacity` parameterizes the same run,
retained leaf, allocator summary and loop construction by a Capacity. Its two premises are exact
local-body and retained-leaf `inlineAt` syntax equations for every kind/site. They are not
semantic or quantum correctness premises. Source-depth and physical conditions remain generated.
The concrete `comparison` capacity supplies sf=17 and tf=127 with kernel-checked equations;
its loop has fuels 19/129 and its enclosing majority call 20/130.

This does not claim universal fuel monotonicity. The source elaborator has qualified saturation
lemmas, and the cited draft interface has no ready-made general fuel transport. New capacity
instances must supply their own scoping equations. The initial development `capacity.log` failed
because rewriting did not unfold `context.pgs`; an explicit `change` exposes the actual resolved
library before using the scope witness. Verifier messages from that failed aggregate are not
final evidence.

`ShorCompare` assembles prepConst(2^bits-N), majority, controlled carry-copy, inverse-majority,
and prepConst(2^bits-N). Its arithmetic accounts for the actual controlled constant-preparation
pitch 3 per bit, the carry pitch 103, and the controlled copy separately. The source parser's
right association is retained. The planned parent conditions are D + 212*bits + 21 <= R and
R + 636*bits + 63 <= M, plus wire separation. These totals require the full generated-condition
check and are not a certificate by inspection.

The first comparator attempt reached the carry copy, then failed the inverse call's record-entry
equality: the copy retains a nonempty record-name map, unlike the old empty-map loop instance.
`record-map-mismatch.log` is failed development evidence. Clearing that map would change the
actual caller state. Capacity now carries the incoming CMap through the existing allocator and
loop constructors; the original-limit `standard` instance accepts an arbitrary map. The inverse
stage passes the actual copy exit map. This extension must retain all past-record conditions.

The map-preserving inverse constructor passed (tail module: 39 seconds). Its entry equalities
now align with the actual copy exit, using `ShorCarryCapacity.standard` with that CMap. This
confirms the earlier mismatch was a genuine empty-map assumption in the consumer. Source and
target lookups, body equalities and both entry equalities are still checked separately.

The final source-body pin passed, but the target pin exposed two compiler details. At a call
barrier the compiler flushes the pending copy run and groups it with the following inverse call;
the target tail is `(copy; inverse); prep`, while the source is `copy; (inverse; prep)`.
The copy's raw site base also contains the neutral additions accumulated through preceding calls.
A standalone compilation of CCX has different site expressions. `target-diagnostic.log` records
the first differing AST location. Copy target syntax is now extracted from the actual resolved
comparison body, and the local production frontend must certify that precise block.

`CitedPacketDraft` converts an existing checked draft through `CitedCallProducer.produce` and
assembles its already-proved packets. `CitedSequenceGrouping.seqRightLeft` proves exactly the
mixed association with separate source and target fuel indices. It reuses source execution,
target Runs, and region composition; the target channel association is definitional. Error and
all amplification factors retain the source/right-associated composition formula. No universal
fuel monotonicity or unchecked target association is used. `CitedPacketCompiler.correct` reuses
the existing resolved packet/compiler endpoint. The original CitedCallProducer is unchanged;
an unused tentative extension was removed and its original bytes restored before verification.
The focused grouping aggregate passed 4,021 jobs with zero errors (`grouping.log`).

Final assembly performance: converting a completed stage with `CitedPacketDraft.ofDraft` timed
out when the stage was still transparent. Moving the existing local irreducibility declaration
before `draft` (rather than only before its condition theorem) fixed the conversion. The final
compiler module passed in 263 seconds at the ordinary 3,000,000-heartbeat limit.
`packet-conversion-timeout.log` is failed development evidence, not a certificate.

Final validation: `ShorCompareContracts` **4,212 jobs, 0 errors**; milestone
`shor-compare-contracts` **480 exports, none missing or rejected**; 3,149 manifest inputs and
888 target inputs. No target dependency or private-workspace mismatch. One unrelated main-tree
file changed during the build (`FormalRV/Examples/CompilerExport/GeneratedCallEntry.lean`);
the validator records it as outside the target closure, and it was preserved. Validation passed.
Final sampled worker peak below 3.4 GiB; no watchdog stops. All eleven new Lean files have lines
strictly under 100 characters and no proof escapes. The original CitedCallProducer was replayed
and checked as part of this aggregate after restoring it.

`ShorCompare.compiler_correct` now closes the actual retained `!ctl!compareConst` call with
source/target fuels 23/133, the actual source-body pin, exact emitted target-body pin, all five
stage admissions and all four record boundaries. Physical admission includes
D + 212*bits + 21 <= R, R + 636*bits + 63 <= M, M < dim and the stated wire separation.
Zero local compilation error retains the full quantitative framework. The frontier is six
controlled leaves and nine controlled parents; whole-program coverage remains 8/10. Full Shor
and GE2021/Gidney2025/CainXu2026 saved target specifications, higher caller instantiations and
complete approximation budgets remain open. No `.qppm`, verify marker or algorithm proof changed.
Nothing committed. No build remains running.

Next: `ctrlCompare` has the same five-stage skeleton, but its masked preparation uses
`2^bits-cst` and the original ctrl wire; the carry-copy destination is flag, and the compiler's
additional control remains __cw. Reuse the checked capacity, map-preserving inverse stage,
actual emitted copy-block extraction and mixed grouping rule. Its preparation admission needs
those roles distinguished. Do not claim the constant-comparison instance proves this sibling.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-carry-capacity-20260915/`.
Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorCompareContracts.validation.json`.


## 25. Controlled masked-comparison endpoint and packet conditional adapter (2026-09-15)

`ShorCtrlCompare.compiler_correct` closes the actual retained `!ctl!ctrlCompare` call.
The full source/target body pins, five stage admissions, four record boundaries and compiler
endpoint are checked. Source/target fuels are 23/133. The formal arguments remain
bits, base, cst, ctrl, flag, __cw, __anc: masked preparation uses the original ctrl,
carry-copy writes flag, and the added global control is __cw. Compilation admission does not
need ctrl != flag; the source algorithm's stronger preconditions are unchanged.

This sibling reuses ShorCarryCapacity, the map-preserving inverse instance, actual emitted
copy-block extraction, CitedSequenceGrouping and CitedPacketCompiler without modifying them.
`CitedPacketBranch.ite` additionally exposes the existing Packet.ite rule for packet-backed
drafts. Both branch admissions and the record boundary remain required; the executed branch
selects its full error/amplification bounds. This is a reusable constructor, not a cAddModN proof.

Physical admission includes D + 248*bits + 21 <= R, R + 744*bits + 63 <= M and M < dim.
The original ctrl, destination flag and global control must satisfy their stated data-interval
separation; global control and scratch have the carry-stage separation. The local compiler
error is zero. This does not discard source approximation or settle Shor's total budget.

| stage | source/target fuels | cumulative sites | cumulative records |
|---|---|---|---|
| masked preparation | 21/131 | 21*bits | 63*bits |
| majority | 20/130 | 124*bits | 372*bits |
| flag copy | 19/128 | 124*bits + 21 | 372*bits + 63 |
| inverse majority | 18/128 | 227*bits + 21 | 681*bits + 63 |
| final masked preparation | 18/129 | 248*bits + 21 | 744*bits + 63 |

Final aggregate `ShorCtrlCompareContracts`: **4,220 jobs, 0 errors**.
Validator `shor-ctrlcompare-contracts`: **499 exports, none missing or rejected**;
3,168 manifest inputs and 896 target inputs; no target/private mismatches.
One unrelated main-tree change, `FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/Qft.lean`, was outside
this target closure and preserved. Validation passed. Eight new Lean files have every line
strictly under 100 characters, and no proof escapes. No `.qppm`, verify marker, source
algorithm proof or commit changed. No build remains running.

The initial comparison build took 29s (stages), 65s (prefix/majority conditions), 53s (tail),
242s (tail conditions), 800s (suffix), and 421s (compiler endpoint). Its sampled peak was
below 3.7 GiB. The final replay checked the conditional adapter in 25s, with a sampled peak
below 2.1 GiB and no watchdog stops. Shared CPU load reached 100%; timings are observed
wall times, not isolated benchmarks. The suffix is an explicit performance follow-up.
A symbolic entry interface must account for targetBody using base.freeVars in capture-avoiding
substitution; that optimization was investigated but not implemented or assumed.

Frontier: six controlled leaves and ten controlled parents. Whole-program coverage stays
**8/10**. Full saved Shor and GE2021/Gidney2025/CainXu2026 target specs, higher caller
instantiations and complete approximation budgets remain open.

Next actual parent: `cAddModN`, whose guarded body calls condAdd, compareConst, condSub,
ctrlCompare, then copies ctrl to flag. Its first condAdd substitutes ctrl for formal flag;
subsequent calls have nonzero allocation/record entries and caller-specific recursion limits.
The current root-zero formal-argument endpoints do not discharge these instantiations.
Reuse explicit capacity, body, entry and hygiene checks; preserve incoming record maps.
The new packet conditional adapter handles the existing branch discipline once those actual
children are available. Do not count the adapter as a proof of the caller.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-ctrlcompare-20260915/`.
Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, `ShorCtrlCompareContracts.validation.json` and
`next-caller-notes.md`. The initial comparison-only build is `initial-comparator.build.log`.

Evidence correction: the copied build wrapper initially retained the previous evidence output
path and overwrote the previous raw ReusableCompilation.build.log (and sidecars) in
`FormalRV-shor-carry-capacity-20260915/evidence`. Its historical validation JSON and hashes
were preserved, but that overwritten log is not their original raw evidence. The wrapper was
fixed, the new initial log copied to this session's evidence, and all previous exports replayed
in the final validated aggregate. `LOG_SUPERSEDED.md` in the old directory records this mistake.
No source proof was overwritten. Use the new final aggregate for current reproducible evidence.

## 26. Masked preparation family and actual modular-adder first child (2026-09-15)

The three `ShorMasked*Family` modules reuse the existing backward run, allocation, loop and
retained-call rules. They accept a symbolic loaded value, site and record entries, incoming
record-name map, checked recursion capacities, and either flag or ctrl wiring. Loop length
is symbolic in the loop layer; the actual retained-call layer uses the bits formal argument.
The constructors keep all generated physical and record-preservation conditions.

`ShorCtrlCompareSuffix` now uses this family with the actual inverse-stage entry and nonempty
record map. Its existing draft signature, condition statement and physical assumptions are
unchanged. The revised suffix and its conditions passed in 414 seconds. The previous 800-second
measurement had shared CPU load, so this is not an isolated performance comparison.

Two syntax traps were checked and resolved:

- A standalone CCX compilation is not the actual emitted loop block. The family extracts the
  latter from the resolved prepMasked gadget. Raw syntax includes a b*25 expression; checked
  scoped allocation still has site pitch 21 and record pitch 63. Do not infer physical pitch
  from the unscoped expression or replace the emitted block with a separately compiled cell.
- A symbolic call entry affects capture-avoiding substitution. The target-body pin checks that
  neither loaded value nor site contains b, proves the exact underBinder result, and pins the
  identity map's free variables and parameter bindings with kernel reduction. Ordinary change
  did not normalize that metadata. No general substitution/compiler commutation was assumed.

The first caller-head checks also failed: the parser represents `not cst = 0` as
`ite (isZero cst) skip work`, and the target's work branch groups the retained-call sequence
separately from the final emitted run. The corrected source pin matches the first sequence
child in the else branch; the target pin matches the first child inside the nested application
in that else branch. Both pins require the actual zero-test and empty then branch.
The failed kernel checks were rejected by the verifier; no partial proof was accepted.
`caller-shape.build.log` and the archived diagnostic record the actual structures.

The empty branch produced by runAt exposed an opaque empty-run preparation count to omega.
`ScopedRunAllocation.empty_preparations` proves that exact count is zero; supplying it to
qppm_solve_closed closes the arithmetic without weakening conditions. Its module needs a direct
RunCertificateProducer import. The diagnostic source and failed logs are retained in evidence.

The next caller instance is `ShorModAddCondAddCompiler`: condAdd(bits,base,cst,ctrl,__cw,__anc),
with ctrl substituted for formal flag, at source/target fuels 28/138 and root-zero entry.
Its preparation uses the new family; its adder uses existing checked carry capacities.
The final preparation uses the actual adder exit. Explicit pins identify the retained call
as the first child of both actual cAddModN bodies. Final validation is recorded below.

Remaining cAddModN work: instantiate compareConst, condSub and ctrlCompare at the preceding
children's actual shifted entries, then the emitted final copy and the guard. Preserve maps,
check argument substitution and recursion capacities, and compose quantitative bounds.
The first-child endpoint is not a full cAddModN proof or a new parent-name endpoint.
The frontier remains six controlled leaves and ten controlled parents; whole-program coverage
remains 8/10. Saved Shor/GE2021/Gidney2025/CainXu2026 target specs and full error budgets remain open.

Evidence/backups: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-prep-family-20260915/`.

Final aggregate `ShorModAddFirstContracts`: **4,230 jobs, 0 errors**.
Validator `shor-modadd-first-contracts`: **538 exports, none missing or rejected**;
3,191 manifest inputs and 906 target inputs; no target/private mismatches. Validation passed.
Three unrelated main-tree changes were recorded outside the target closure and preserved:
Audit/Gidney2025/HoareLoop1Coherent.lean, Compile/DeclaredRecordCompilerCertificate.lean,
and Examples/CompilerExport/RetainedFamilyDomain.lean (all under FormalRV/).

`ShorModAdd.compiler_correct`, both actual caller-head pins, all three stage admissions and
both record boundaries are accepted. Admission includes D + 248*bits <= R,
R + 744*bits <= M and M < dim, with the stated data/control/scratch separation.
Local compiler error is zero within the full approximation relation; no source error is dropped.

The final compiler module took 131s. The initial checked stage times were 30s (preparation),
95s (adder construction), 116s (adder admission) and 145s (final preparation/admission).
The initial aggregate's sampled worker peak was below 3.7 GiB; final replay below 3.2 GiB.
No watchdog stops. Ten new Lean files and the revised suffix have lines strictly under 100
characters and no proof escapes. Two redundant post-solver omega steps produce linter warnings;
they do not affect the accepted proofs. No `.qppm`, verify marker, algorithm proof or commit
changed. No build remains running.

Final evidence: `evidence/ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, and `ShorModAddFirstContracts.validation.json`.
The failed caller-head attempt and its checked stages are in `caller-pin-refusal.build.log`.
Both temporary diagnostic modules were archived in evidence and removed from the source tree.

## 27. Complete controlled modular-adder compiler endpoint (2026-09-15)

CLOSED: `ShorModular.compiler_correct` proves compiler correctness for the actual retained
`!ctl!cAddModN(bits,base,N,cst,ctrl,flag,__cw,__anc)` call, at root-zero entry and
source/target fuels 31/142. It composes all four actual retained children, their incoming
record maps and shared boundaries, the emitted final CCX, and the actual isZero-cst guard.
The target groups the four calls before a separately flushed final run. Both complete
source/target body pins and every actual child-position pin are accepted.

| stage | source/target fuels | cumulative sites | cumulative records |
|---|---|---|---|
| condAdd with ctrl substituted for flag | 28/138 | 248*bits | 744*bits |
| compareConst | 27/137 | 460*bits+21 | 1380*bits+63 |
| condSub, including its retained condAdd | 26/136 | 708*bits+21 | 2124*bits+63 |
| ctrlCompare | 25/136 | 956*bits+42 | 2868*bits+126 |
| final controlled copy | 25/139 | 956*bits+63 | 2868*bits+189 |

The full work is 29/140 and the guarded body 30/141. Admission requires
D + 956*bits + 63 <= R, R + 2868*bits + 189 <= M, and M < dim, with the theorem's
explicit data/control/scratch bounds and separation. These discharge the generated
conditions; no arbitrary admission premise remains in the compiler endpoint.
The local compiler error is proved zero inside ApproxLowersUpToJunkOn, retaining the
quantitative framework. This does not assert zero source or whole-program approximation.
No source algorithm was reproved or source approximation allowance discarded.

Reusable additions:

- ShorConstant*Family supplies constant preparation with a symbolic loaded value,
  allocation/record entry, incoming record map, checked capacities and binder hygiene.
  Its cell is the actual emitted loop cell, with site/record pitches 3/9.
- CitedPacketEntry.callWithEntryBodies takes explicit entry and source/target body pins.
  Output summaries are direct fields; semantic production reuses the existing call rule.
  It resolved an implicit entry-matching timeout in the shifted comparison assembly.
- CitedEmptyDraft exposes the existing checked skip producer for an empty retained branch.
- CitedSequenceSuffix.seqFourRightSuffix matches the actual five-stage source/target
  grouping, retaining all quantitative bounds and four record boundaries. It does not
  assume general associativity or fuel transport.
- Four internal comparison boundaries and call admission are separately checked lemmas.
  The public admission statement and its assumptions are unchanged. This resolved the
  combined-proof heartbeat failure without increasing proof limits.

Testing exposed and corrected these failures; keep the archived logs:

1. Unqualified CMap and an invalid combined open command were rejected during construction.
2. Implicit packet-entry matching exhausted 3,000,000 isDefEq heartbeats. The explicit-entry
   adapter passed with the same body obligations and unchanged semantics.
3. The first subtraction assembly incorrectly omitted its retained condAdd call. The kernel
   rejected its source-body pin. The corrected internal body is 24/134, condAdd 25/135, and
   condSub 26/136; internal capacities reserve both call levels. Physical bounds are unchanged.
4. A condition rewrite did not see through ofDraft; an explicit change exposes the same predicate.
5. Combining all fourth-child conditions exhausted 3,000,000 whnf heartbeats after 959s.
   Separate boundary/admission lemmas passed; the corrected assembly took 1732s. This is
   successful checking within the same limits, not a runtime speedup claim.

Do not treat a partial ACCEPTS line as a complete proof. During the failed combined-proof
attempt, an ACCEPTS conditions (axioms: []) recovery message appeared even though the kernel
reported that constant missing and rejected produced. The aggregate failed. Final acceptance
requires the successful build, all expected exports, and matching source/dependency hashes.

Final aggregate ShorModularContracts: **4,260 jobs, 0 errors**.
Validator shor-modular-contracts: **651 exports, none missing or rejected** (113 additional
exports over the prior 538-export aggregate). **983 manifest inputs; 936 target inputs;
no missing inputs, unresolved paths, or main/private mismatches.** Validation passed.
Thirty new Lean files have all lines strictly below 100 characters and no proof escapes.
The final aggregate's sampled worker peak was 4.950 GiB; no watchdog stops. No build from
this session remains running. Other sessions and unrelated changes were preserved.

Selected measured times: corrected subtraction preparation 383s, arithmetic construction 84s,
arithmetic admission 275s, suffix 322s, complete assembly 271s; fourth-child construction 68s,
prefix/majority admission 676s, tail 67s, tail admission 649s, suffix 667s, assembly 1732s;
final copy 915s, parent assembly 37s, compiler endpoint 41s, aggregate 16s. Shared memory
pressure affected earlier attempts. These are observed wall times, not isolated benchmarks.

The old 3,191-input manifest included historical cache extras. This session archived that
baseline as HistoricalComplicatedPrograms.sources.json and used the unchanged snapshot helper
on the actual target plus its standard supplementary inputs, avoiding unrelated removed
Gidney modules. The target closure grew from 906 to 936 inputs. The validator independently
checked the entire closure and hashes; no verification criterion was weakened. See
snapshot-scope.md for the baseline details.

Frontier: six controlled leaves and **eleven controlled parent names**. Whole-program coverage
remains **8/10**. The full saved Shor .qppm correctness statement does not exist yet. Higher
modMulConst, modMulInPlace and shifted modMulMCP instances, whole-program source-spec transport,
and complete approximation budgets remain open, as do the three-audit saved target specs.
No .qppm, verify marker, source algorithm proof or commit changed in this milestone.

NEXT BIG MILESTONE: checked callee specialization for actual operand expressions, shifted
entries, incoming maps and data offsets, connected to the production provider interface.
Exercise it on modMulConst's loop: literal base 2, loaded value (a*2^w)%N, control
2+(2*bits+1)+w and literal flag 1. The later modMulInPlace @ shift(bits) also needs a
checked offset interface. Root-zero formal-argument endpoints do not discharge these cases.
Reuse SourceScopedSubstitution and the packet/embed rules, but prove the needed target
transport or produce the exact substituted bodies through a checked symbolic family.
Do not assume universal compiler/substitution commutation; rotation merging can change.
Check actual body pins and every retained call level before expensive admission proofs.

Performance remains a follow-up: consider proved entry/cursor evaluation and free-variable
summaries before reducing preceding drafts, and inspect the existing projection/scalar cache.
Numerical equality of entries is not the syntactic equality required by atEntry. Direct
metadata fields in the remaining transport adapters are another unmeasured candidate.
None of these proposed optimizations or general instantiation rules is claimed proved here.

Evidence/backups: C:/Users/yezhu/.codex/scratch/FormalRV-shor-modadd-compare-20260915/.
Final evidence is evidence/ReusableCompilation.build.log, its .memory.json,
ReusableCompilation.sources.json, ShorModularContracts.validation.json, and static-check.json.
Failed attempts: map-namespace-refusal.build.log, implicit-packet-entry-timeout.build.log,
missing-subtraction-call.build.log, packet-condition-wrapper.build.log, and
fourth-condition-timeout.build.log. next-caller-notes.md records concrete remaining interfaces.


## 28. Checked packet-provider bridge and next-caller pins (2026-09-15)

The modular-adder packet now participates in the certificate-directed production frontend.
This closes a provider integration gap: CitedCallFrontend's body provider accepted only native
Checked drafts, while the completed modular-adder assembly is packet-backed. The new
CitedPacketFrontend reuses the existing local production frontend and packet composition rules.
It supports retained calls, sequences, conditionals, shifted placement and both forward-loop
associations. It still requires supplied loop layouts and exact substituted callee bodies.

Reusable infrastructure:

- CitedPacketStructure supplies packet embed/forRange/forRangeH and checked layout assembly.
  CitedPacketStructureCompatibility proves each agrees with lifting the corresponding native
  draft, including all admission conditions, resource summaries and quantitative bounds.
- CitedBodyCatalog keys certificates by both fuels, site entry, record entry, incoming record
  map, data offset and exact substituted source/target syntax. Metadata stays direct under
  key equality; only the semantic evidence is transported. Native-provider lifting and checked
  fallback composition are available. A missing certificate returns none; no call is inlined
  as a fallback. This is exact-instance registration, NOT a general substitution theorem.
- ShorModularProvider registers the existing formal-argument body at 30/141, and proves that
  the actual frontend builds its retained parent call at 31/142. The selected draft has exactly
  the previously proved conditions and full Bounds. Fuel, entry, map and offset mismatches are
  refused. No source algorithm was reproved and no error term was discarded.

ShorMultiplicationSyntax checks the actual controlled source/target caller shapes:

1. modMulConst is the w loop calling cAddModN with base 2, value (a*2^w)%N,
   control 2+(2*bits+1)+w, flag 1 and the two controlled-twin arguments. Source capture passes.
   The registered formal-argument root certificate is PROVED REFUSED for these actual operands.
   This is evidence that the specialization gap remains, not multiplication correctness.
2. modMulInPlace retains modMulConst(a), swapAccMult, modMulConst((N-ainv)%N).
3. IMPORTANT shifted-caller detail: controlled modMulMCP copies the outer __cw into
   bits+(3*bits+3), embeds modMulInPlace at shift(bits) with local control 3*bits+3 and local
   scratch 3*bits+4, then repeats the copy before the final encodeAdapter. The full source
   shape and actual target's first embedded call are pinned. The target firstEmbed helper is
   explicitly a syntax probe; it is not a target semantics or a proof of the surrounding runs.

Validation: ShorPacketProviderContracts **4,267 jobs, 0 errors**. The independent validator
accepts **696 exports** (45 additional over 651), with **990 manifest inputs, 943 target inputs**,
no missing/rejected exports, unresolved paths, unrecorded inputs or main/private mismatches.
Seven new Lean files have all lines below 100 characters and no proof escapes. Final sampled
worker peak 3.006 GiB; no watchdog stops. No own build remains running. The preceding accepted
milestone's evidence is preserved. Nothing is committed.

Testing corrected dependent-match simplification in cite_of_body, an equality-to-True lookup
simplification, missing explicit types in compatibility lemmas, and implicit callee indices.
One own provider attempt was stopped at 457s before completion; it is not accepted evidence.
Keeping the completed callee draft opaque and supplying indices explicitly gave a successful
32s provider check in the final aggregate. This is an observed run, not an isolated benchmark.
No proof limits were increased. The final syntax module checked in 39s; aggregate gate in 18s.

Evidence/backups: C:/Users/yezhu/.codex/scratch/FormalRV-shor-packet-provider-20260915/.
Accepted evidence: ReusableCompilation.build.log, its memory report and sources manifest,
ShorPacketProviderContracts.validation.json and static-check.json under evidence/.
Historical failed/interrupted attempts remain separately named. snapshot-scope.md explains
using the actual target closure plus standard supplementary inputs, without stale cache extras.

NEXT: produce the exact cAddModN body instance for addArgs at the loop's live site/record entry,
map, offset and fuels, then provide its layout and discharge admissions through the new packet
frontend. Generalize the existing symbolic leaf/stage families or prove the needed target
transport; do not reuse the root certificate by changing the environment alone. The later
shifted caller must include both control-copy runs and the actual local control/scratch operands.
The catalog and frontend now provide the integration interface, but do not supply those missing
specialization proofs. Full saved Shor .qppm correctness, whole-program source-spec transport,
complete approximation budgets and three-audit saved target specs remain open. Coverage stays
8/10, with six controlled leaves and eleven controlled parent names. No .qppm or verify marker
changed in this milestone.


## 29. Symbolic masked-preparation instance and multiplication operands (2026-09-15)

The retained !ctl!prepMasked leaf now has a symbolic operand family, checked loop layout,
packet body catalog entry and production frontend selection theorem. It accepts expression
operands for bits/base/value/mask/control/scratch and symbolic data offset, site entry and
record entry, plus an arbitrary incoming record map. Capture hygiene and layout checks remain
explicit; generated physical admissions remain required. Existing family modules are unchanged.

ShorMultiplicationMasked instantiates this family with the actual modMulConst operands:
base 2, value (a*2^w)%N, mask 2+(2*bits+1)+w and controlled-twin control/scratch arguments.
actual_preparation_pin ties this to the substituted prep child of the declared modular adder.
The frontend selects that exact retained call at fuels 26/136. Its full generated conditions
are discharged for w<bits, offset+3*bits+3<=D, offset+control<D, control outside [2,3*bits+2],
D+site+21*bits<=R, R+record+63*bits<=M and M<dim. No incoming-map restriction was added.
Its local compiler error is zero; this does not erase source or whole-program approximation.

Reusable proof details:

- CitedAllocationSummary.Summary.retarget transports only the allocation evidence and keeps
  circuit/cursor fields direct. Transporting the whole summary across a non-reflexive equality
  obstructed the loop cursor checks. The new adapter resolved that issue.
- Symbolic CCX output equality uses the existing LocalGateMergeForms.merged_ccx theorem.
  It is NOT definitional equality, and no universal compiler/substitution commutation is assumed.
- ShorMaskedInstanceConditions.run_conditions provides numeric cell admission with explicit
  three-wire bounds/distinctness and resource separation. The actual multiplication instance
  discharges the enclosing loop/call conditions through the existing closed-condition tactics.
- The provider is exact-instance registration with body pins, capture checks and full bounds;
  no target call is silently inlined and no new target semantics is assumed.

Validation: ShorMaskedInstanceContracts has **4,277 jobs, 0 errors**. The independent
shor-masked-instance-contracts validator accepts **730 exports** (34 additional over 696),
with **1,000 manifest inputs, 953 target inputs**, and no missing/rejected exports, unresolved
paths, unrecorded inputs or main/private mismatches. Nine new Lean files have all lines below
100 characters and no proof escapes. Final sampled worker memory is recorded alongside the
accepted build log. No watchdog stops occurred. No .qppm, verify marker or commit changed.

Evidence/backups: C:/Users/yezhu/.codex/scratch/FormalRV-shor-masked-instance-20260915/.
Accepted evidence: evidence/ReusableCompilation.build.log, its .memory.json,
ReusableCompilation.sources.json, ShorMaskedInstanceContracts.validation.json and static-check.json.
The historical-extra baseline is empty as in section 28; actual target closure and standard
supplementary inputs are fully validated. Another session's Gidney2025 .prog change was retained.

Failed attempts are separately retained. Testing caught the non-definitional symbolic CCX pin,
whole-summary transport obstruction, source-capture simplification, loopLayoutOK namespace,
and an ambiguous unqualified guard in simp. The latter silently defeated the helper tactic's
try-simp phase; qualifying ShorMaskedInstance.guard and simplifying under loop binders closed
the actual arithmetic. Only the final aggregate and matching validator count as acceptance.

NEXT: specialize remaining modular-adder children (carry/constant/comparison/subtraction) for
actual multiplication operands and live entry/offset/map, then assemble the exact cAddModN
instance and modMulConst loop. Reuse existing off/site/record support in ShorCarryFamilyDraft;
its remaining limitations include formal operands and incoming map, not offset support.
This milestone supplies ONE multiplication leaf, not the entire modular-adder specialization.
Later modMulInPlace and shifted modMulMCP must include both control-copy runs and their actual
local control/scratch operands. Full saved Shor .qppm correctness, whole-program source-spec
transport, total approximation budgets and three-audit saved target specs remain open.
Whole-program coverage stays **8/10**, with six controlled leaves and eleven controlled parent
names; symbolic instances do not count as new completed whole programs.


## 30. Constant family, multiplication carry loops and base-2 adder (2026-09-15)

The next multiplication specializations pass without changing the existing proofs or semantics.
ShorConstantInstance supplies symbolic bits/base/value/control/scratch operands, arbitrary data
placement, site/record entries and incoming record maps. It reuses the existing symbolic CX
normal form, allocation retargeting, checked loop assembly and packet catalog/frontend rules.
Body pins and capture hygiene tie it to the actual !ctl!prepConst declaration. Physical
admission remains generated; the generic cell admission is proved separately.

ShorMultiplicationConstant pins the substituted constant-comparison preparation at base 2,
value 2^bits-N, control __cw and scratch __anc. Both comparison positions are checked at their
existing recursion limits: prefix 25/135 and suffix 22/133. With symbolic named offset/site/record
and arbitrary incoming map, all generated conditions pass under:

- offset+2*bits+3<=D, offset+control<D, control outside [2,2*bits+2];
- D+site+3*bits<=R, R+record+9*bits<=M and M<dim.

Both frontend selections and zero local compiler error are proved. The generic family accepts
arbitrary argument expressions subject to its hygiene, so callers can construct exact catalog
instances; it does not assert unrestricted compiler/substitution commutation.

ShorMultiplicationCarry supplies all three actual base-2 cells: MAJ, UMA and MAJinv, at
arbitrary off/site/record expressions and incoming record map. The operands are 2+2*k,
2+2*k+1, 2+2*k+2, __cw, __anc. This is an actual-base specialization, not a theorem for arbitrary
control/scratch expression syntax. The cell conditions are discharged for the standard 20/130
body capacity and symbolic named entries, with explicit wire separation, 103 sites and 309
records. ShorMultiplicationCarryLoops supplies checked ascending and descending layouts and
drafts with arbitrary off/length/site/record expressions and map. Their generated loop
conditions are not separately claimed discharged for every abstract expression instance.

ShorMultiplicationAdder composes the ascending MAJ and descending UMA chains into the retained
!ctl!adder call at 25/135, with actual args [bits,2,__cw,__anc]. The reverse chain uses the
forward chain's actual exit scope, record base and map. The source pin ties this call to the
substituted modular-addition child. Its entire generated condition set is proved for symbolic
named offset/site/record and arbitrary incoming map, using 206 sites and 618 records per bit.
Admission requires offset+2*bits+3<=D, bounds on control/scratch, both outside [2,2*bits+2], their
mutual inequality, D+site+206*bits<=R, R+record+618*bits<=M and M<dim. Local compiler error is zero
inside the existing quantitative draft relation. No inherited source error is dropped.

IMPORTANT composition boundary: the adder convenience draft is indexed by .var "offset",
.var "site" and .var "record". Its numeric admission is universal over those values, but this
is NOT a transport theorem for arbitrary caller entry expressions. Use the arbitrary-expression
carry loop constructors to assemble exact caller instances, or extend the wrapper with proved
binder hygiene/body pins and direct metadata. Do not repeat the earlier trap of changing only
the environment and claiming an exact catalog match at different expression indices.

Validation: ShorMultiplicationLeavesContracts **4,289 jobs, 0 errors**. Independent validator
shor-multiplication-leaves-contracts accepts **783 exports** (53 additional over 730), with
**1,012 manifest inputs, 965 target inputs**. No missing/rejected exports, unresolved paths,
unrecorded inputs or main/private source mismatches. Twelve new Lean files have all lines
below 100 characters and no proof escapes. Final sampled peak 3.039 GiB, no watchdog stops.
No own build remains running. No .qppm, verify marker, source algorithm proof or commit changed.

Evidence/backups: C:/Users/yezhu/.codex/scratch/FormalRV-shor-constant-instance-20260915/.
Final evidence under evidence/: ReusableCompilation.build.log, its .memory.json and sources
manifest, ShorMultiplicationLeavesContracts.validation.json, validation-output.json and
static-check.json. The first constant-family build rejected an incorrect namespace and extra
argument in the symbolic CX normal-form reference; both were corrected. Partial acceptance
from that failed build is not evidence. Subsequent constant family, carry-loop and full adder
aggregates passed. Historical manifests/evidence from the previous milestone are preserved.

NEXT: exact-entry assembly of prepMasked/adder/prepMasked into the multiplication condAdd,
then complete the actual modular comparison and subtraction stages and the cAddModN instance.
The inverse carry loop is now available too. Retain every child call level and establish exact
source/target body pins, admission and shared boundaries. Then assemble modMulConst, followed
by modMulInPlace and shifted modMulMCP including both control-copy runs and actual local
control/scratch expression arguments. General symbolic normal forms for multi-gate carry runs
are not proved here; the base-2 specializations use checked existing backend reductions.
Full saved Shor .qppm correctness, whole-program source-spec transport, total approximation
budgets and three-audit saved target specs remain open. Coverage stays **8/10**; controlled
leaf/parent-name counts stay six/eleven because these are instances of already-counted names.


## 31. Actual multiplication conditional-adder assembly (2026-09-15)

ShorMultiplicationCondAdd now assembles the actual multiplication condAdd instance from
prepMasked, adder and prepMasked, preserving all child calls. The middle adder is reconstructed
at prepFirst's actual exit scope/record expressions and map; it does not reuse the named-entry
standalone adder by changing only the environment. Cleanup starts at the actual middle exit.
The parent call at 28/138 has exact declared source/target body pins and a source pin to the
substituted ShorModAdd.parentSource under the multiplication addArgs.

All generated physical conditions and both shared record boundaries are discharged. Admission
uses w<bits, offset+3*bits+3<=D, offset+control<D, offset+scratch<D, control outside
[2,3*bits+2], scratch outside [2,2*bits+2], control!=scratch, D+site+248*bits<=R,
R+record+744*bits<=M and M<dim. Intermediate limits are 21/63 per bit for preparation and
227/681 per bit through the middle. The final conditional call has zero LOCAL compiler error
inside the full packet bounds; inherited source and whole-program errors are not discarded.

The production frontend selects this exact conditional-adder certificate. Its catalog key
contains fuels 27/137 for the body, .var "site", .var "record", the incoming map, .var "offset",
and exact substituted source/target body syntax. Parent recursion limits remain 28/138.
This is a completed actual-operand conditional call, not the complete cAddModN or modMulConst.
Its external entry syntax is still the named site/record/offset expressions. General numeric
admission is not a proof that a different outer-loop expression key matches this registration.

Reusable addition: CitedPacketEntryTransport supplies CitedPacketDraft.atEntry with direct
output metadata and proof-only transport across exact input-state equalities. Its conditions
and complete Bounds are proved unchanged. This allows packet cleanup reuse without casting
the entire packet record and obstructing subsequent metadata reduction.

Five explicit exit summaries pass for the assembled call:

- allocation site evaluates to site+248*bits;
- record cursor evaluates to record+744*bits;
- incoming record-name map is preserved exactly;
- lower record boundary is R+record;
- upper record boundary is R+record+744*bits.

These are numerical evaluation summaries, NOT syntactic rewrites of arbitrary entry keys.
Use them for admission/accounting and preserve exact expression-level caller pins separately.

Validation: ShorMultiplicationCondAddContracts **4,296 jobs, 0 errors**. Independent validator
shor-multiplication-condadd-contracts accepts **810 exports** (27 additional over 783), with
**1,019 manifest inputs, 972 target inputs**. No missing/rejected exports, unresolved paths,
unrecorded target inputs or main/private mismatches. Seven new Lean files have all lines below
100 characters and no proof escapes. Final sampled worker peak 3.559 GiB; no watchdog stops.
No own build remains running. No .qppm, verify marker, source algorithm proof or commit changed.

Evidence/backups: C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-condadd-20260915/.
Final files under evidence/: ReusableCompilation.build.log, its .memory.json and sources
manifest, ShorMultiplicationCondAddContracts.validation.json, validation-output.json and
static-check.json. Previous milestone evidence remains untouched. Initial failures are retained
separately: condadd-1 used qppm_kernel_rfl on a membership proposition rather than an equality;
use of_decide_eq_true followed by the kernel check. condadd-2's provider rewrite needed explicit
unfolding of named parent source/target syntax before build_call. The full physical-admission
proof passed in that run; only the final aggregate and independent validator count as acceptance.
The condition and resource modules are slow but passed without raising proof limits.

NEXT: instantiate compareConst at this exact exit. The existing comparison has five stages:
constant preparation, majority chain, flag-copy CCX, inverse carry chain, constant cleanup.
Use the symbolic constant family and base-2 carry loop constructors, at actual preceding
scope/record/map expressions; multiplication's flag operand is literal 1. Preserve the emitted
target grouping with CitedPacketDraft.seqRightLeft, not a guessed right-associated target.
The original cumulative comparison limits are 460*bits+21 sites and 1380*bits+63 records;
re-establish them with the live initial entries. Then specialize condSub and ctrlCompare,
include the final flag-copy run and actual isZero guard, and assemble the cAddModN instance.
The multiplication loop's expression entry/hygiene specialization remains after that.
Later modMulInPlace and shifted modMulMCP must include both control-copy runs and actual
local control/scratch expression operands. Full saved Shor .qppm correctness, source-spec
transport, total approximation budgets and three-audit saved target specs remain open.
Coverage stays **8/10**, with six controlled leaf names and eleven controlled parent names.


## 32. Actual multiplication constant comparison (2026-09-15)

The comparison is assembled at the conditional adder's exact returned scope, record cursor
and map. Its five stages retain constant preparation, majority, flag copy, inverse majority
and cleanup. Source and emitted target association are separately pinned; seqRightLeft
preserves the compiler's grouping. The parent call uses fuels 27/137 and its body uses 26/136.

All generated stage admissions, shared boundaries and the zero local compiler-error theorem
passed. Cumulative exits from the original entry are site+460*bits+21 and
record+1380*bits+63. The incoming comparison boundary is R+record+744*bits.
These are evaluation summaries; they do not establish an arbitrary outer-loop expression key.

### Corrected record-map claim

The first aggregate rejected an auxiliary claim that the incoming map was unchanged. We
inspected allocation semantics and proved the actual output: the exposed flag-copy CCX adds
42 bindings, the old map remains the list tail, and the output differs from the input.
The constructed certificate already threaded the returned map correctly. No required
condition or quantitative bound was weakened. Tail preservation does not assert that new
bindings cannot shadow existing names. Loop-local measurements had concealed this distinction
in earlier examples because loops return their incoming map.

### Next

Instantiate subtraction at this exact output, preserving both condSub and its nested condAdd.
Then instantiate controlled comparison, final flag copy and the actual isZero guard before
assembling the complete multiplication cAddModN. Next come the outer multiplication-loop
entry, modMulInPlace and shifted modMulMCP with both control-copy runs and actual local
control/scratch expressions. Saved Shor correctness, source-spec transport and total
approximation remain open. Coverage stays 8/10, with six controlled leaf names and eleven
controlled parent names. No saved .qppm or source algorithm proof changed.

Final aggregate build and independent validation are pending when this draft is written.

Evidence and backups: C:\Users\yezhu\.codex\scratch\FormalRV-shor-multiplication-compare-20260915/; comparison-1 failed the false map claim.
comparison-2 passed Records and Resources but was manually stopped during Provider after
829 seconds. It is not an accepted aggregate. comparison-3 tests local predecessor opacity
in Provider and rebuilds changed shared dependencies. Final validation remains pending.


## 33. Explicit catalog selection and multiplication subtraction follow-up (2026-09-15)

CitedPinnedCatalog now provides entry, supplied, cite and build. The entry uses explicit
scope/cursor equalities and atEntry; selection uses the original callWithEntryBodies packet.
The proofs keep the callee abstract and retain its complete conditions and bounds. All four
exports passed a direct Lean/axiom check in an isolated diagnostic workspace.

The concrete comparison provider now applies these rules. All five of its exports passed;
the diagnostic module finished in 89.15 seconds, versus the previous approach stopped while
still unfinished at 829 seconds. The comparison aggregate import also passed (27.95 seconds).
These are diagnostic checks with copied cached dependencies, NOT source-matched aggregate
acceptance. The aggregate rebuild against changed shared dependencies is still required.

Ten new ShorMultiplicationSubtract modules prepare the actual next caller. The operands are
bits, base 2, complement 2^bits-N, mask 1, __cw and __anc. Every child uses the preceding
actual scope, cursor and returned record map. Both condSub and its nested condAdd remain.
Preparation, the retained adder, both nested call levels, the actual call pin and zero local
error passed diagnostic export checks. Prefix and middle admission also passed, in 392.4 and
418.97 seconds. Cleanup admission passed in 484.5 seconds; combined conditions in 221.86,
resources in 444.11, provider in 88.11, and the aggregate import in 21.34 seconds.
All 13 diagnostic modules passed, including 39 accepted export lines and no rejected exports.
The copied dependencies still require the separate source-matched aggregate check.
The unused fallback after prefix discharge was removed; the final aggregate checks that cleanup.

Expected validator export totals are now 847 for comparison and 877 including subtraction.
They are expectations, not acceptance counts. The new files contain no proof escapes and
all Lean lines are below 100 characters. No .qppm or source algorithm proof changed.

Diagnostic evidence and backups:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-diagnostic-20260915/.
General-rule initial tests:
C:/Users/yezhu/.codex/scratch/FormalRV-pinned-catalog-20260915/.
comparison-3 and comparison-4 were manually stopped after preserving completed dependency work.
They are not accepted aggregates. The current full target is ShorMultiplicationSubtractContracts,
running as subtraction-1 under the separate final evidence directory below. It includes the
corrected provider and four-export general rule, plus all ten subtraction modules. Its snapshot
has 1,045 files and reuses all 24 reader stamps. Do not snapshot over that workspace while it runs.
Final evidence: C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-subtract-20260915/.
After a successful build, copy its log to ReusableCompilation.build.log and invoke the validator
with --milestone shor-multiplication-subtract-contracts and this final evidence directory.
Then report actual exports, source mismatches and jobs; 877 is only the expected export count.
See the diagnostic resume.json for active sessions and required next steps.

## 34. Actual guarded modular addition: diagnostics complete (2026-09-16)

**The new diagnostic batch passed; source-matched aggregate acceptance is pending.**

Ten ShorMulCtrlCompare modules instantiate the fourth child after actual subtraction. The
preparation value is 2^bits minus the actual multiplication constant; its mask is the actual
multiplication bit wire. The retained parent receives the uncomplemented constant. All ten
modules and all 36 export gates passed. The returned name map adds another 42 bindings:
incoming+84 in total. The prior map remains the list tail; this is not an unchanged-lookup
claim. Cumulative exits are site+956*bits+42 and record+2868*bits+126.

Six ShorMulModular modules assemble the four retained children, final flag-copy CCX, and
actual isZero guard. All six modules and 24 export gates passed. The parent arguments are
ShorMultiplication.addArgs. The entry uses symbolic variables site, record and offset, and
an arbitrary incoming record map. Source/target body pins, every generated admission,
quantitative exits and production frontend selection are checked. This is not yet the
outer multiplication-loop entry expression or shifted MCP specialization.

The guarded call restores the incoming name map at its exit, by the existing branch rule.
Allocation still advances: site+956*bits+63 and record+2868*bits+189. The lower boundary is
R+record and the upper boundary is R+record+2868*bits+189. No algorithm was reproved.

### Reusable approximation integration and proof performance

Read HANDOFF_ShorApproximation_2026_09_15.md before approximation work. The full QFT error
and synthEps budget are already proved there; whole-program prefix composition remains open.
That lane identifies exposed forward CCX copies as a remaining amplification integration.

CitedContractiveForward.runAt reuses PrimitiveRunPacket.produce and the existing retained
packet adapter. It preserves the ordinary run's complete conditions and allocation metadata,
and proves Bounds.exact. All three exports passed diagnostically in 24.66 seconds. The new
final flag copy uses this constructor and has a checked full-bound identity. Existing
comparison and controlled-comparison copies have not yet been upgraded. Local error_zero
alone does not establish unit amplification for the full prefix.

The final-copy admission proof rewrites incoming site/record evaluations with the checked
controlled-comparison summaries before scalar discharge. Clear the used summary hypotheses
before qppm_prepare_closed, which simplifies at *; otherwise it repeats the large reductions.
The statement and bounds are unchanged. Original module check: 661.16 seconds. Current
proof: 46.45 seconds, all five exports accepted. An intermediate attempt was deliberately
stopped at 265.81 seconds and is not accepted evidence. CitedCompilation.md documents this.

### Evidence and current build

The new batch has 63 accepted diagnostic export checks across 17 modules, zero failed
modules and zero tested-source mismatches. All Lean lines are below 100 characters; no
proof escapes occur. These checks used copied cached dependencies, so they do not replace
source-matched aggregate validation. The earlier subtraction/pinned-selection diagnostic
batch separately passed 39 export checks across 13 modules.

New-batch durations include: controlled-comparison Assembly 540.82s, Records 134.06s,
Resources 480.13s, Provider 56.63s; modular Assembly 31.41s, Conditions 33.96s,
Resources 628.24s, Provider 41.88s, aggregate import 17.05s.

Diagnostic root:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-diagnostic-20260915/.
Its evidence/current-diagnostic-summary.json identifies accepted logs, source hashes and
the cache-provenance limitation. summarize-current.py regenerates it. The final proof-only
recheck emitted to evidence/ModularFinal-summary.olean, avoiding replacement of an import
artifact while dependent checks were running. Public definitions and statements did not
change. The full build uses the current source, including this proof refactor.

The subtraction aggregate was deliberately stopped after job 4353/4416 to extend the target.
Its log and memory report remain in the subtraction evidence directory; it is not accepted.
Completed dependency outputs were retained. The new ShorMulModularContracts snapshot has
1,062 files and 1,023 modules, and reused all 24 reader stamps. The full build is running:

C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-modular-20260916/evidence/.

See diagnostic resume.json for active sessions. Do not snapshot over the warm workspace
while it runs. On success, copy modular-1.build.log and its memory report to the standard
ReusableCompilation.build.log names. Run validate_checked_calls.py with milestone
shor-mul-modular-contracts and the new evidence directory, then verify the snapshot. The
expected cumulative export count is 940; this is not an accepted aggregate count yet.

finish.py in the new build root is already running. It waits for a successful full build,
then copies the completed log/memory report and runs both milestone validation and snapshot
verification. It refuses a failed or memory-stopped build. Check its result before manually
repeating validation. resume.json records both active sessions. The diagnostic watchdog's
sampled peak was 4.812 GiB, with no memory-limit stops; static-check.json covers 38 Lean files.

### Remaining scope

Full-program coverage stays 8/10. No saved .qppm obligation or source algorithm proof changed.
Next are the actual outer multiplication-loop entry, in-place multiplication and shifted MCP
caller with both control-copy runs and actual local control/scratch expressions. Exact key
matching still requires syntax-level entry and operand evidence; numerical agreement alone
does not supply it. Saved target transport and whole-program approximation remain open.

For the outer loop, reuse CitedAllocationSummary.loopLayout. It requires an unconditional
CitedScopeSummary at site zero for counting, a second summary at the exact iteration site,
and allocation evidence at the exact iteration record expression. A packet's produced field
alone supplies Runs only after physical admission; do not silently treat it as unconditional
counting evidence. The existing masked/constant and base-2 carry constructors already accept
arbitrary off/site/record expressions. Generalize the parent construction with explicit binder
hygiene and direct metadata, keeping scope/allocation summaries alongside the packet, rather
than substituting environment values into the named-entry certificate. The scalar exit
theorems are useful for admission but do not by themselves prove loopFootprint or recordPitch
syntax. This inspection introduced no new semantics or unproved transport premise.

## 35. Modular-addition aggregate accepted (2026-09-16)

The source-matched ShorMulModularContracts build completed successfully: 4,433 jobs.
Its milestone validator accepted all 940 cumulative export gates, with none missing or
rejected and no unresolved or unrecorded target inputs. All 1,015 target inputs match.
The sampled maximum worker working set was 5.327 GiB; no memory watchdog stops occurred.
Evidence is in the section 34 modular build directory, especially
ShorMulModularContracts.validation.json and ReusableCompilation.build.log.memory.json.

The broad snapshot check reported two main-checkout changes outside this target's closure:
FormalRV/Audit/CainXu2026/CainXu2026.prog and
FormalRV/Audit/Gidney2025/Gidney2025.prog. The milestone validator explicitly marks both
target_dependency=false. Its success is valid; the separate broad snapshot check is not
clean. finish.py therefore exited after that broad check rather than printing its final
all-checks-passed message. Do not erase those reports or describe every snapshot input as
unchanged. No unrelated input was reverted.

Next work adds unconditional retained masked-preparation loop/call scope and allocation
summaries at arbitrary entry expressions, using the existing structural summary constructors.
These support outer-loop counting without deriving syntax facts from physical admission.
The new evidence directory is
C:/Users/yezhu/.codex/scratch/FormalRV-shor-loop-summaries-20260916/evidence/.
No whole-program coverage increase follows from the accepted modular-addition milestone.

## 36. Unconditional leaf-loop layouts accepted (2026-09-16)

ShorMultiplicationLayoutContracts passed 4,438 build jobs. Independent milestone validation
accepted all 964 cumulative export gates (24 new), with no missing/rejected exports,
unresolved paths or source mismatches. The broad snapshot check also passed: all 1,067
manifest inputs match, including 1,020 target inputs. All 24 reader stamps were reused.
The final build's sampled peak worker memory was 3.039 GiB, with no watchdog stops.

Evidence: the loop-summaries-20260916 directory from section 35. The accepted build is
layout-3.build.log, copied to ReusableCompilation.build.log. See
ShorMultiplicationLayoutContracts.validation.json, snapshot-verification.json and
static-check.json. Earlier layout-1 and layout-2 builds also succeeded; their manifests
are retained, but the final milestone includes all four new modules and 24 exports.
All new Lean lines are below 100 characters, with no proof escapes. No jobs remain running
in this lane. Unrelated approximation and other-session processes were left alone.

New modules:

- ShorMaskedInstanceSummaries: five exports, unconditional loop/call scope and allocation
  summaries, and preservation of the incoming record map.
- ShorConstantInstanceSummaries: the corresponding five exports for constant preparation.
- ShorMultiplicationMaskedEntry: six exports, the actual multiplication operands at arbitrary
  offset/site/record expressions, original named-entry compatibility, and exact equality of
  scope and allocation exits with the existing admitted packet.
- ShorMultiplicationCarrySummaries: eight exports, ascending and descending scope/allocation
  summaries at arbitrary entries, with exact packet-exit agreement for both directions.

These reuse CitedScopeSummary and CitedAllocationSummary constructors. Calls use the proved
target-body pin and ScopedCallBoundary.inline_id. No parent is scoped by expanding its full
call tree. Counting and allocation evidence require syntax hygiene but no physical admission.
The existing packet's conditions and bounds are unchanged. CitedCompilation.md documents
the pattern and the difference between unconditional counting and admitted semantics.

Next: lift the majority/unmajority chain calls and adder/conditional-addition parents to
arbitrary expression entries, carrying these summaries alongside the packets. Preserve exact
body substitution, loop-binder hygiene and cursor-map equalities. Then do the comparison,
subtraction and guarded modular-addition parents; use their unconditional counting and record
width evidence in CitedAllocationSummary.loopLayout for the actual outer w loop. The new
leaf summaries do not by themselves establish that outer loop's footprint or record pitch.
Carry operands still use named control/scratch expressions; MCP's shifted actual operands
also need specialization. Saved target transport and whole-program approximation remain open.
Whole-program coverage remains 8/10, and the saved Shor .qppm correctness statement is absent.

## 37. Arbitrary-entry carry chains and adder accepted (2026-09-16)

ShorMultiplicationChainContracts passed 4,444 build jobs. The independent milestone validator
accepted all 995 cumulative export gates (31 new), with none missing/rejected and no source
mismatches. Broad snapshot verification also passed: 1,073 manifest inputs and 1,026 target
inputs. All 24 reader stamps were reused. The final build's peak sampled worker working set
was 2.698 GiB, without memory watchdog stops. No build remains running in this lane.

Evidence root:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-chain-entry-20260916/evidence/.
The accepted final log is chain-5.build.log, copied to ReusableCompilation.build.log.
Read ShorMultiplicationChainContracts.validation.json and snapshot-verification.json.
static-check.json covers all six new Lean files: no lines at or above 100 and no proof escapes.

The new construction accepts arbitrary site, record and offset expressions, arbitrary incoming
record maps, and the existing Capacity witness. Operands retain multiplication's actual base
2 and named bits/control/scratch. A caller-site hypothesis excluding local binder k is explicit.
The first chain's exit is addIndex site ((bits - 0) * 103). Its binder hygiene is derived,
and the second chain enters at that exact site and the first chain's exact record cursor.

New modules and accepted exports:

- ShorMultiplicationChainSyntax (5): source/target body pins for the majority and unmajority
  chain calls, plus the binder-substitution proof at arbitrary sites.
- ShorMultiplicationChainEntry (8): retained packets, unconditional scope/allocation summaries,
  and exact packet-exit agreement for those two calls.
- ShorMultiplicationAdderEntry (9): derived entry hygiene, sequential assembly, exact adder
  body pins and retained adder call. The second child consumes the first child's actual exit.
- ShorMultiplicationAdderSummaries (6): body/call summaries, exact packet-exit agreement and
  incoming record-map preservation. These require no physical-admission hypothesis.
- ShorMultiplicationAdderEntryProvider (3): catalog entry, provider and production-frontend
  selection at the same exact symbolic entry and fuel pair.

All generated physical conditions and complete quantitative bounds remain in the packets.
This is not a new discharge of outer-loop admission, a whole-prefix unit-amplification result,
or a closed saved-target correctness theorem. The named-entry adder and its earlier admission
proof were not edited. The new construction uses the same local chain producers; no quantum
algorithm proof was repeated.

### Representation trap and resolution

The first two syntax checks failed because identity-map free variables needed an explicit
closed equality before append_nil; preserve their failed logs as non-acceptance evidence.
The third build exposed that CitedCallDraft.callWithEntryBodies transports an entire draft
through body equalities. A hypothesis-dependent binder pin leaves that transport opaque to
metadata reduction. Applying old loop-exit equalities directly to its call exits failed.
This does not show different semantics or refute the desired exit equality.

The final construction reuses CitedPacketDraft.callWithEntryBodies, whose metadata fields
are direct, converting existing forward/backward drafts through ofDraft first. The existing
loop-exit theorems then apply, and the adder summaries compose without expanding the parent.
No core adapter or old declaration was changed. CitedCompilation.md records the pattern.
chain-4.build.log is a successful intermediate build; chain-5 includes the frontend provider.

### Next work

Lift conditional addition to arbitrary entries using ShorMultiplicationMaskedEntry and
ShorMultiplicationAdderEntry. Thread both packets and unconditional scope/allocation summaries
through preparation, adder and final preparation. Derive b/k hygiene at each actual exit,
instead of assuming numerical equality supplies a syntax key. Then lift comparison/subtraction
and guarded modular addition similarly; inverse-majority call specialization is still needed
for comparison (only its underlying descending loop summary exists so far).

Use the resulting unconditional count and record-width facts in the actual outer w loop's
LoopLayout. The outer footprint/pitch, admission, shifted MCP operands and both control-copy
runs remain open, followed by saved-target transport and whole-program approximation.
Whole-program coverage stays 8/10; saved Shor .qppm correctness is not yet proved.

## 38. Arbitrary-entry conditional addition and full bounds accepted (2026-09-16)

ShorMultiplicationCondAddEntryContracts passed 4,452 build jobs. Milestone validation accepted
all 1,050 cumulative export gates, with zero missing/rejected exports or source mismatches.
Broad snapshot verification passed for all 1,081 manifest inputs, including 1,034 target inputs.
All 24 reader stamps were reused. The final build's sampled peak worker working set was
3.33 GiB, without watchdog stops. There are no running builds in this lane.

Evidence root:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-condadd-entry-20260916/evidence/.
The final accepted log is condadd-3.build.log, copied to ReusableCompilation.build.log.
See ShorMultiplicationCondAddEntryContracts.validation.json and snapshot-verification.json.
The two earlier builds also succeeded. All five new Lean files pass the line-length and
proof-escape scan in static-check.json. No existing arithmetic implementation was changed.

### Construction and approximation integration

ShorMultiplicationCondAddEntry composes the actual preparation, adder and final preparation
calls at arbitrary offset/site/record expressions and an arbitrary incoming record map.
Its source and target are exactly ShorMultiplicationCondAdd's existing actual-operand syntax.
The two hypotheses exclude local binders b and k from the incoming site expression; the
necessary hygiene at subsequent exits is derived, not assumed. The new prepExit/adderExit
expressions match the preceding packets definitionally, including the ascending/descending
loop syntax distinction. The body uses fuels 27/137; the retained parent uses 28/138.

ShorMultiplicationCondAddSummaries constructs scope and allocation evidence independently of
physical admission. The three child summaries compose structurally. Exact packet-exit
agreement and incoming record-map preservation are proved. No parent is checked by expanding
its complete call tree. ShorMultiplicationCondAddEntryProvider proves production selection
from a catalog containing the exact symbolic entry and body pins.

Read HANDOFF_ShorModularBounds_2026_09_16.md for the separate accepted approximation work.
ShorMultiplicationEntryBounds reuses its generic ShorPreparationUnitBounds, ShorCarryUnitBounds
and CitedUnitBounds theorems. It proves Bounds.exact (error zero and all three amplification
bounds one) for the new arbitrary-entry majority/unmajority, adder, both preparations and
conditional-addition call. The generic exact-prefix composition law therefore preserves the
entire bound of a later approximate suffix. This is stronger than local error_zero alone.
No shared approximation module was modified and no quantum algorithm was reproved.

There are 33 newly written export checks: entry assembly 11, summaries 12, provider 3, bounds 7.
The cumulative milestone additionally includes 22 reused quantitative checks (9 generic,
10 preparation, 3 carry), explaining the increase from 995 to 1,050. Those 22 are not newly
proved results from this turn. Every generated physical condition remains in the packets;
outer-loop admission and whole-program approximation are not discharged by this milestone.

### Next work

Lift the comparison call to arbitrary expression entries following this conditional-addition
exit. Reuse ShorConstantInstanceSummaries and the existing arbitrary-entry carry summaries;
specialize the inverse-majority parent with explicit target-binder hygiene. The exposed CCX
must retain its actual record-name map and use the proved contractive packet, following the
separate approximation milestone. Then lift subtraction and controlled comparison and
assemble arbitrary-entry guarded modular addition with matching unconditional count/allocation
evidence. Only then build the actual outer w-loop footprint/pitch and admission proofs.

Shifted MCP operands, both control-copy runs, saved-target transport and the whole-program
approximation theorem remain open. Coverage stays 8/10; saved Shor .qppm correctness is absent.

## 39. Arbitrary-entry comparison and predecessor connection accepted (2026-09-16)

ShorMultiplicationCompareEntryContracts passed 4,461 build jobs. Milestone validation accepted
all 1,111 cumulative export gates (61 newly written), with no missing/rejected exports,
unresolved paths or target-input mismatches. All 1,043 target dependencies match the snapshot.
The final build's peak sampled worker working set was 3.056 GiB; no watchdog stops occurred.
No build remains running in this lane.

Evidence root:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-compare-entry-20260916/evidence/.
The accepted final log is compare-5.build.log, copied to ReusableCompilation.build.log.
Read ShorMultiplicationCompareEntryContracts.validation.json. Of the 1,090 broad manifest
inputs, the main-checkout FormalRV/Audit/Gidney2025/Gidney2025.prog changed during the build.
The validator marks it target_dependency=false. Milestone validation passed, but broad
snapshot verification failed on that unrelated input; preserve the report and do not claim
every manifest input is unchanged. No unrelated change was reverted. All 24 reader stamps
were reused. static-check.json covers nine Lean files, with no long lines or proof escapes.

### Accepted construction

The comparison now accepts arbitrary offset/site/record expressions and an incoming record
map. It uses the existing actual operands (base 2, constant 2^bits-N, flag 1 and named
control/scratch). Local b/k binder hygiene is derived at every intermediate site. All five
children remain retained: preparation, majority, exposed CCX, inverse majority, preparation.
The body has fuels 26/136 and the parent call 27/137. Exact source/target pins, independent
scope/allocation summaries, packet-exit agreement and production frontend selection pass.

The exposed copy uses CitedContractiveForward.runAt. Its record map grows by exactly 42
bindings. The inverse chain accepts its exact returned ancilla names and record map; the
callee starts a fresh local ancilla scope, and the final preparation preserves the returned
record map. copy_map_retained proves equality to that actual map, not to the incoming map.
No unchanged-lookup assumption is made. Full Bounds.exact is proved for the comparison and
its five stages. The generated physical conditions are retained, not universally discharged.

ShorMultiplicationCompareAfterCondAdd.calledAfter instantiates this comparison at the actual
arbitrary-entry conditional-addition exit, with binder hygiene derived from that predecessor.
Its unit bounds also pass. The preceding cursor is used syntactically; there is no substitution
of numerical environment values for an entry equality.

New exports: CitedRunSiteHygiene 3, inverse entry 7, copy entry 9, comparison entry 14,
comparison summaries 15, bounds 6, provider 3, predecessor connection 4 (total 61).
The reusable hygiene module proves free-variable preservation for a site increment, one
primitive rotation and a whole run. The concrete copy pins its exit to finalBase and reuses
this theorem, avoiding emitted-run expansion for binder reasoning. CitedCompilation.md
documents this and distinguishes site hygiene from record-map preservation.

The first two builds failed during construction (an unreduced target equality and use of
Lean's reserved keyword scoped as an identifier); their logs remain non-acceptance evidence.
The third and fourth builds succeeded. The fifth rechecks the final line wrapping and adds
the actual predecessor connection. No old arithmetic or approximation declaration was edited.

### Next work

Lift subtraction to arbitrary entries using its actual operands from
ShorMultiplicationSubtractPreparation: bits, base 2, complement, mask 1, control/scratch.
Reuse the arbitrary-entry adder and masked-preparation summaries with the existing subtraction
capacities. Preserve both nested calls (condSub and condAdd), then instantiate at calledAfter's
exact exit, including the copy's expanded record map. Prove unit bounds alongside the layout.
Then lift controlled comparison and compose guarded modular addition at arbitrary entries.

The outer w-loop counting footprint/pitch and admission, shifted MCP operands, both control
copies, saved-target transport and whole-program approximation still remain open. Coverage
stays 8/10; the saved Shor .qppm correctness theorem does not exist yet.

## 40. Arbitrary-entry subtraction accepted; modular entry work in progress (2026-09-16)

ShorMultiplicationSubtractEntryContracts passed 4,467 build jobs and 1,146 cumulative export
checks (35 new), with no missing/rejected exports or source mismatches. All 1,049 target
dependencies match across 1,096 manifest inputs. Evidence is in
C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-entry-20260916/evidence/;
the accepted log is subtract-2.build.log. The first build failed only because the generated
bounds file repeated three imported declarations; those duplicates were removed, and the
second build checks the corrected file and the actual predecessor connection.

Subtraction composes masked preparation, the existing arbitrary-entry adder and final masked
preparation using its actual complement operands and old capacities. The body has fuels
24/134, nested condAdd 25/135, and outer condSub 26/136. Both retained calls are preserved.
Independent scope/allocation summaries, exact packet exits, incoming map preservation, full
Bounds.exact and production selection pass. calledAfter uses comparison's actual exit after
conditional addition, preserving its expanded record map. Physical conditions are retained.

The same scratch root contains additional work for arbitrary-entry controlled comparison,
the final contractive copy, guarded modular addition and unconditional layout summaries.
These are not accepted until ShorMulModularEntryContracts and its milestone validator pass.
Evidence for that build is in evidence-modular/. modular-1 was interrupted without a final
report after accepting the controlled comparison provider. modular-2 was stopped because a
snapshot was still running when the build was started; it is not acceptance evidence. A fresh
snapshot completed before modular-3 was launched. Consult the root resume.json and the newest
build report before resnapshotting. No saved whole-program Shor theorem is claimed.


## 41. Arbitrary-entry guarded modular addition accepted (2026-09-16)

ShorMulModularEntryContracts passed 4,479 build jobs and all
1,238 cumulative export gates. There are 127 newly written checks since
section 39: subtraction 35, controlled comparison 51, final copy 9, modular assembly 11,
provider 3 and independent summaries 18. No exports are missing/rejected. Milestone source
validation reports 0 mismatches across 1,108 manifest
inputs, including 1,061 target dependencies. The peak sampled worker working
set was 3.657 GiB, with no watchdog stops. All 18 new Lean files pass static-check.json.

Evidence root:
C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-entry-20260916/evidence-modular/.
The accepted log is modular-3.build.log, copied to ReusableCompilation.build.log.
Read ShorMulModularEntryContracts.validation.json and snapshot-verification.json for the
individual checks. modular-1 was interrupted without a completion report; modular-2 was
deliberately stopped after detecting overlap with an unfinished snapshot. Neither is acceptance
evidence. modular-3 began only after a fresh snapshot completed and checks the entire final tree.
No build remains running in this lane. No old arithmetic/approximation declaration was edited.

### Closed construction

Subtraction retains its nested condAdd and condSub calls at arbitrary offset/site/record
expressions and arbitrary incoming CMap (section 40). Controlled comparison now does likewise
for its actual complement-masked operands: body 24/135, parent 25/136. Its exposed CCX uses
CitedContractiveForward.runAt at 21/131, preserves all 42 additional record bindings, and passes
the actual map and ancilla names to the existing arbitrary-entry inverse-majority call.
Scope/allocation summaries, exact exits, full Bounds.exact and frontend selection all pass.
calledAfter uses subtraction's actual exit, itself following comparison and conditional addition.
Local b/k hygiene is derived at every such site; no numerical environment equality is used as
a syntactic entry key.

ShorMulFinalCopyEntry handles the final CCX at 25/139 using the same contractive constructor.
ShorMulModularEntry composes the four retained arithmetic calls and that final copy via the
existing seqFourRightSuffix adapter. Its work packet is 29/140, guarded body 30/141 and parent
!ctl!cAddModN call 31/142. Source and target are exactly the existing actual multiplication
syntax; source_pin/target_pin and frontend_selects check the actual saved call bodies.
The work and parent have full Bounds.exact, preserving a later approximate suffix's budget.
The guard restores the incoming record map as proved by restores_map, while retaining internal
copy bindings for every intervening child. All generated physical conditions remain present.

ShorMulModularEntrySummaries composes unconditional child scope/allocation evidence using
Summary.app and Summary.ite; it never obtains counting evidence by assuming physical admission.
It exposes workScope/workAllocation, bodyScope/bodyAllocation, scope/allocation, exact
packet-exit agreement and allocation_map. Its dimension/entry parameters feed syntax witnesses
only; no conditions hypothesis is required. This provides the full actual modular-addition
body needed by CitedAllocationSummary.loopLayout, including zero-iteration counting.

### Next work

Build the actual outer w-loop layout for ShorMultiplication.sourceConst/targetConst using
ShorMulModularEntry.scope at site zero for counting, the corresponding symbolic iteration site,
and ShorMulModularEntry.allocation at the exact recordPitch cursor. Prove the actual syntactic
loopFootprint/recordPitch and binder hygiene. The old named-entry numeric resource results
(956*bits+63 sites; 2868*bits+189 records per body) are guidance, not substitutes for these
syntax equalities. Generalize physical admission to these arbitrary entries before closing
the loop packet. Its full bounds can reuse the now-proved Bounds.exact child and loop laws.

Then compose in-place multiplication, its swap adapter and inverse multiplier, instantiate
MCP's actual shifted control/scratch operands and both outer control-copy runs, and transport
to the saved target. The whole-program approximate QParamSpecPPM obligation in Shor's .qppm
still does not exist. Existing readout/QFT approximation results must be integrated without
dropping their error. Coverage remains 8/10; this milestone closes a compositional prerequisite,
not the whole-program proof.


## 42. Joint-certificate compiler refactor (2026-09-16, in progress)

The user requested the missing reusable compiler theorem, proof simplification, and deletion
of superseded code. Work/evidence/backups are in:
`C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916`.
See its `resume.json` before building; do not snapshot while its own build is running.

Accepted focused milestone: `CertifiedFrontendContracts`, 4,154 jobs, no errors, peak worker
2,467,094,528 bytes, no memory stops (`frontend-contracts-2.build.log`). This includes:

- `CertifiedPacket.Certificate`: semantic packet plus unconditional scope/allocation equations.
- Joint sequence, branch, shifted embedding, retained-call, and loop constructors.
- `CertifiedFrontend.compile`: actual compiler/synthesis plus joint certificate production.
  Loop layouts are inferred from body certificates, with refusal for missing evidence.
- `CertifiedCompiler.Generated.correct`, `.exact_source`, `.approximate_source`:
  source-spec transport with generated admission, preserving errors and amplification.
- `CertifiedCatalog`: reuses exact instance keys and selects opaque joint callee certificates.
- `CertifiedPacket.run`: existing contractive primitive theorem and allocator theorem together.
- Regressions: both loop associations preserve the old conditions and bounds; compiler endpoint;
  zero-trip missing-callee refusal; retained parameterized call with strictly positive Rz error.

Performance trap: generated certificates and all metadata comparisons passed, but the semantic
endpoint exhausted memory when elaboration unfolded the entire producer. Prove metadata first,
then mark the concrete generator locally irreducible. `Generated.raw_eq` identifies its artifact
from compiler determinism and a compiler-output equation without reducing the certificate.
The repaired focused suite stays below 2.47 GB; do not revert to endpoint unfolding.

Shared tactic repairs are tested: `qppm_kernel_rfl` keeps local lets in its closed helper,
instantiates its closed terms, and applies only genuine forall arguments. Both local-let tests
pass with no axioms in `KernelSyntaxRegression`. `qppm_discharge_conditions` now recognizes
`CitedPacketDraft.Draft.conditions`, tested by the positive-error regression.

Pending production acceptance: three multiplication copy-entry modules use the joint run
constructor; modular addition composes joint children once, projects scope/allocation, and its
provider returns joint certificates. `work_compatible` checks equality of its entire former
semantic packet. `ShorMulModularEntrySummaries.lean` is temporarily import-only; delete it and
its aggregate import only after the migrated target passes, then rebuild and validate.
At this checkpoint `contracts-3.build.log` is running against the larger Shor hierarchy.
The main source also simplifies `copyCertificate` to reuse the final copy's joint certificate;
that small change still needs the next snapshot. No legacy file has been deleted yet.

This is not completion of the requested all-proof migration. Other older families still use
separate summaries, and exact-instance fuel/substitution families remain explicit. The frontend
is conservative and may refuse unsupported syntax; this is not a completeness theorem for every
compiler-accepted input. Whole-Shor saved-artifact correctness and the later multiplication/MCP
chain remain open. Coverage remains 8/10; no Shor `.qppm` correctness statement has been added.


Additional main-only work while that rebuild runs: `CertifiedRecursiveFrontend` constructs
uncached declared callee bodies recursively, with a typed cache for proof sharing. Its
`compile` needs no supplied callee proof; generated admission is still mandatory. The new
`CertifiedRecursiveRegression` checks a two-level retained call hierarchy, refusal by the old
local-only provider, and the sum of two strictly positive truncation errors. These two modules
have NOT been snapshotted or built yet; they are now imported by `CertifiedFrontendContracts`
for the next build. Do not count them as accepted based on the earlier 4,154-job result.

Additional §42 progress: `frontend-contracts-4.build.log` accepts complete modules for configurable `CertifiedFrontend.buildWith`, `CertifiedCatalog`, `CertifiedContractiveFrontend`, `CertifiedRecursiveFrontend`, and `CertifiedRecursiveRegression`. The nested regression supplies no callee proof and retains the sum of two positive truncation errors. Its old local-only provider refuses the same input. This is not aggregate acceptance: the additional non-Clifford test initially lacked a tactic import and an explicit theorem type. Its source index was also corrected from 3 to 2: `rzRotSym` uses primitive depth `k+1`, so index 3 is truncated and must not be called exact. The main fixture is corrected; the latest running snapshot predates the index correction. See scratch `resume.json` for live build IDs. The production build was paused at 4323/4492 to test this framework extension; no legacy deletion or whole-program coverage increment.

§42 accepted framework extension: `frontend-contracts-8.build.log` passes 4158 jobs. `evidence-frontend/CertifiedFrontendContracts.validation.json` validates all 72 required exports with no missing/rejected exports or source mismatches. Peak worker 2545872896 bytes; no memory stops. Includes recursive uncached callee construction, typed cache preservation, nested positive error sum, exact non-Clifford unit bounds, and physical admission. The non-Clifford fixture uses source index 2 and its actual layout: three preparations, nine record wires, measurement ancilla 13, dimension 14. Earlier failures are retained as negative evidence; the corrected admission proof is the original discharge tactic. Production migration validation has resumed in `contracts-4.build.log`; no legacy deletion or whole-Shor coverage increase yet.


## 43. Certificate fuel reuse and concurrent-source revalidation (2026-09-16)

`CertifiedFuel` proves target scoping and retained-call execution monotone in fuel. Its joint
certificate lift keeps conditions, bounds, output, allocation and exits unchanged. Source fuel
reuse uses the existing `SourceSequenceAssociation.fuel_eq` and requires `groundAfter`; do not
replace that premise with call-freedom or one-step stability (Elab contains refutations).
`CertifiedFuelCatalog` checks groundness once and reuses a callee at larger fuel bounds while
requiring every non-fuel key field to match. Insufficient source or target fuel is refused.
`CertifiedFuelRegression` raises the existing phase-call certificate from fuels 3/2 to 9/8;
its original positive error and conditions survive, and the endpoint is `generated.correct`.

Direct combined kernel check `fuel-catalog-diagnostic-4.log` passed: 24 clean exports, exit 0,
peak worker 2344865792 bytes, no memory stops. The earlier diagnostics retain parser/proof
errors and are not acceptance evidence. `CertifiedFuelContracts` and the validator milestone
`certified-fuel-contracts` register normal aggregate validation; that build is pending.

Production attempt `contracts-4.build.log` reached 4369/4496 through subtraction preparation.
It was explicitly stopped, not passed, after snapshot verification found a concurrent main
change to `FormalRV/QParamPPM/File.lean`. That change rejects malformed call placements and
duplicate gadget declarations. It belongs to another session and is preserved. The parser is
in the core proof dependency chain, so the old snapshot cannot establish current-source
acceptance. Frozen attempt evidence is in scratch `evidence-production-attempt/`.

The new snapshot for `CertifiedFuelContracts` includes the current parser: 828 files, 797
modules, 18 stamped readers, no unresolved paths. `fuel-contracts-1.build.log` is running.
After that passes, validate and preserve its evidence, then snapshot/build the full
`CertifiedCompilerContracts` migration. Main-only simplifications after the fuel snapshot:
`ShorMulModularChildren` now cites existing exit lemmas instead of eight repeated reductions;
`ShorMulModularEntry.exits_match` uses the two generic certificate projection theorems.

The obsolete modular summary is still an import-only compatibility shim. Delete it and its
aggregate import only after the production replacement passes, then rebuild/validate.
No deletion, broad all-proof completion, or whole-Shor coverage increase has occurred.
Coverage remains 8/10. See scratch `resume.json` for current process/session identifiers.


Performance observation for future import cleanup: the new compiler certificate still inherits
parser dependencies through both `AllocatedNormalization -> PPMCompileNorm -> FromQppm -> Spec`
and `CitedCompile -> Synthesis -> Obligation -> SpecParse`. Thus unrelated parser edits trigger
rechecking the semantic theory and old Shor proofs. No import split was attempted in this run;
removing reader imports blindly would break clients that rely on their transitive macros.
The three copy-entry `exits_match` proofs now also use the generic certificate projections;
these are main-only pending the next production snapshot, along with the modular-child edits.


## 44. Framework build passed; second concurrent parser change (2026-09-16)

`fuel-contracts-1.build.log` finished successfully: 4162 jobs, all 96 required exports present
and accepted, peak worker 2566737920 bytes, no memory stops. However, validation is NOT
current-checkout acceptance: `FormalRV/QParamSpec/Parser.lean` changed during the build to
parse exponentiation right-associatively. The validator reports exactly that target-dependency
mismatch, and its success flag is false. Preserve that distinction. Evidence is frozen under
scratch `evidence-fuel-1/`. The earlier source-match accepted framework remains the historical
4158-job/72-export checkpoint; no production-migration aggregate has passed in this run.

`CertifiedContext` passed its separate five-export direct check (context-diagnostic-2.log,
exit 0, peak 2243366912 bytes). It transports only the default-context fuel; actual certificate
fuel changes still require CertifiedFuel's proof. Main increaseGenerated now uses this helper
instead of duplicating record reconstruction. The latest combined diagnostic initially caught
two over-aggressive lint cleanups in refusal lemmas; they are corrected and the rerun is pending.
The registered fuel milestone now includes CertifiedContext (expected 101 exports, not yet
aggregate-accepted). Main source also removes one unused Catalog simp argument.

`ShorMulModularFamilyProvider` is new and still unbuilt. It instantiates the proved family at
the requested entry, checks exact bodies and hygiene, and reuses it at body fuels >=30/141.
It includes a context-default-fuel adapter. A source-only diagnostic proved groundAfter 30 for
the actual !ctl!cAddModN declaration (one export, exit 0, peak 2201772032 bytes). Earlier direct
attempts to check the full provider could not load temporarily missing old dependency objects;
those are not proof failures or acceptance. The provider's key proof reuses the existing body
pins instead of reducing compilation again. The full production aggregate now imports it.

An optional async question asks whether the parallel parser edits have settled; no code-work
approval is needed. Continue consolidating independently, then validate against a fresh current
snapshot. No obsolete file has been deleted. The summary shim still awaits successful production
replacement validation. No whole-Shor .qppm theorem, coverage increment, or all-proof completion.

### Current continuation: consolidated diagnostic and production rebuild

The combined `fuel-context-diagnostic-2.log` passed all 36 exports, exit 0, peak worker
2450944000 bytes, no memory stops. It checks Context, Catalog, Fuel, FuelCatalog and the
positive-error fuel regression together, including the corrected refusal proofs.

`contracts-5.build.log` now checks the full CertifiedCompilerContracts production migration.
Its fresh snapshot contains 1131 inputs, 1092 modules and 24 stamped readers, including both
parser changes above. Read-only verification at 2026-09-17T02:45Z found no input mismatches.
The build is still running; do not count it as accepted. Scratch resume.json records its
session and Lake process. Do not resnapshot that warm workspace while the build runs.


## 45. Certified compiler refactor and cleanup validated (2026-09-17)

The post-cleanup `CertifiedCompilerContracts` build passed **4501 jobs**. Milestone validation
accepted all **1346 required exports**, with none missing/rejected, no unrecorded target inputs,
no unresolved paths and **zero source mismatches**. The snapshot contains 1130 inputs and 1091
modules. Peak worker memory was 3461533696 bytes; there were no memory stops.

Final evidence:
`C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence-post-cleanup-8/`
(`contracts-8.build.log`, its memory report, and `CertifiedCompilerContracts.validation.json`).
The accepted pre-cleanup 4502-job/1346-export result is preserved in `evidence-pre-cleanup-7/`.
No build is still running for this milestone.

### What is now consolidated

* `CertifiedCompiler.Generated` connects actual compilation and gadget resolution to a joint
  semantic/scoping/allocation certificate. `correct`, `exact_source` and `approximate_source`
  consume generated admission conditions and the existing source proof. Compiler error and
  source-error amplification remain explicit. This is soundness of successful certified
  generation, not completeness for every program accepted by the raw compiler.
* `CitedPacketCompiler` owns the shared packet-level semantic and specification transport.
  Checked-call, backward-call and certified-generation interfaces delegate to it. All eight
  affected public theorem statements were preserved exactly. Backward packets use their proved
  `forget` consequence; no backward property is inferred from a forward bound.
* Joint structural constructors, inferred ascending/H-loop layouts, coherent run certificates,
  recursive callee construction and exact-key certificate caches are aggregate-validated.
  Context-default fuel transport is distinct from actual fuel increase. Fuel increase requires
  source `groundAfter`; source/target bodies and all other cache-key fields still match exactly.
* Three production copy entries and guarded modular addition now use the joint certificates.
  Child exits are cited from existing theorems. Scope/allocation summaries and their agreement
  follow from the composed certificate. The modular family provider handles symbolic allocation
  entries and offsets, checks binder hygiene, and supports body fuels at least 30/141. It is not
  an arbitrary gadget-argument specialization theorem.

### Proof reuse with measured effect

`ShorMulModularResources` now derives scope exit using a kernel-checked syntax bridge,
`ScopedRunAllocation.finalBase_eval`, and the preceding callee's proved scope exit. Record exit
and upper boundary cite that callee's record exit; lower boundary is definitional. All five
public statements are unchanged. The module took 1124 seconds in contracts-7 and 70 seconds in
contracts-8. These are observed build times, not a controlled performance guarantee. The final
aggregate validates the new proof bodies and all their consumers.

### Deletion completed

`ShorMulModularEntrySummaries.lean` is deleted, and its sole remaining aggregate import is
removed. Its former separate layout construction has been replaced by joint-certificate
projections in `ShorMulModularEntry`. The original 199-line file and the final compatibility
shim are backed up outside the checkout. No remaining Lean source references the deleted
module. The post-deletion build and validation above passed. Other still-used legacy proofs
were preserved. Nothing was committed.

### Evidence classification correction

A raw snapshot check reported a concurrent edit to Gidney's `Gidney2025.prog`. I initially
called it a target dependency. The milestone validator established `target_dependency=false`:
it was in the broader recorded input set, outside this target's actual closure. Therefore the
pre-cleanup validation succeeded. The final snapshot includes that edit and has no mismatches.
Do not equate every broad snapshot mismatch with a target-validation failure.

### Remaining scope

Whole-program coverage remains **8/10**. The saved whole-Shor `.qppm` correctness theorem does
not exist yet. The outer multiplication loop, shifted MCP connection, complete whole-program
admission and error-budget integration remain open. The QFT truncation/error-budget results
already exist; do not describe all Shor approximation as unproved. A generic retained-call
descending producer and arbitrary argument specialization are not supplied by this milestone.
The broader migration of all producer proofs is unfinished. No quantum algorithm was re-proved.
The next step is to consume these validated interfaces for the enclosing Shor composition.


## 46. Actual multiplication loop generated through the new interface (2026-09-17)

After the cleanup milestone, the new interface was applied to the actual outer loop in
`!ctl!modMulConst`. `ShorMultiplicationCertifiedLoop` uses `CertifiedFrontend.build` with
`ShorMulModularEntry.familyProvider` at source/target fuels 32/143. Its success is kernel-proved.
The certificate, scope summary and allocation summary come directly from that construction;
there is no new manual loop-layout derivation.

`compiled` runs `CitedCompile.compile` on the declared source body. `resolved_pin` and `raw_eq`
identify the result with the actual declared target body, which retains its modular-addition
call. `generated` reuses the already-proved library resolution and the default-fuel adapter.
Its compiler correctness theorem is a two-line application of `Generated.correct` and `raw_eq`.
Exact/approximate source-spec transfer is available through the same Generated interface.
The theorem retains the generated error bound; it does not assume that bound is zero.

The registered aggregate passed **4502 jobs and all 1355 required exports** (nine new loop
exports), with zero missing/rejected exports, zero unrecorded/unresolved target inputs and
zero source mismatches. Snapshot: 1131 inputs, 1092 modules, 24 stamped readers. The new module
built in 98 seconds; peak worker memory was 5848965120 bytes, with no memory stops.
Frozen evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence-outer-loop-9/`,
`contracts-9.build.log` and `CertifiedCompilerContracts.validation.json`. The preceding accepted
cleanup evidence is frozen in `evidence-post-cleanup-8/`. No build is still running.

Scope: the actual outer-loop producer and conditional compiler endpoint are now closed.
`compiler_correct` still explicitly requires the generated physical admission conditions;
those are not discharged here. This is the declared multiplication body at the root entry,
not a theorem specializing every argument/placement of every multiplication call. Shifted MCP,
whole-program admission/specification/error-budget composition, and the broader all-proof
migration remain open. The saved whole-Shor `.qppm` theorem still does not exist; coverage is
unchanged at **8/10**. Do not carry forward section 45's older statement that the outer-loop
producer itself is still missing.


## 47. Evaluated-entry transport and explicit loop resource bounds (2026-09-17)

The registered `CertifiedCompilerContracts` aggregate passed **4504 jobs and all 1368 required
exports**, with zero missing/rejected exports, zero unrecorded/unresolved target inputs, and
zero source mismatches. Snapshot: 1133 inputs, 1094 modules, 24 stamped readers. Current evidence
is `C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence/`,
`contracts-11.build.log` and `CertifiedCompilerContracts.validation.json`.
The preceding loop-resource acceptance (4502 jobs, 1360 exports) is frozen in
`evidence-loop-resources-10/`. No build remains running.

### Actual loop results

`ShorMultiplicationCertifiedLoop` now proves five additional facts:

- `exact_flag` and `error_zero`: the actual generated multiplication loop contributes zero
  compiler error. This says nothing about removing an approximate source's own error.
- `lower_boundary`: the generated root record interval starts at `R`.
- `upper_boundary`: under the standard parameter environment, it ends at
  `R + (2868 * bits + 189) * bits`.
- `record_interval_fits`: the explicit capacity bound and `D <= R` imply that both generated
  record endpoints fit. This is only the outer interval condition, not full physical admission.

All four pre-existing theorem statements were checked to be textually unchanged. The expensive
normalization is behind the scalar boundary theorem, so its consumers can use rewriting.
The updated loop module took 893 seconds in contracts-10; peak worker memory was 6491058176
bytes with no memory stops. This is an observed shared-machine run, not a performance guarantee.
The final contracts-11 run replayed that accepted module and built the new transport modules;
its peak worker memory was 2547924992 bytes, with no stops. One non-failing sequence-style
linter warning remains in the new boundary proof; no proof obligation was skipped.

### Reusable entry transport

`FormalRV/QParamSpecPPM/ProductionEntryTransport.lean` supplies six checked rules. With context,
source, fuel and environment fixed, equal evaluated offset/site/record entries preserve the
primitive run's entire admission predicate. Equal record bases preserve run interval endpoints;
skip admission has the corresponding record-value rule. Literalizing placement values is a
corollary. These particular predicates do not inspect the cursor map; no equivalence of
compiled circuits or arbitrary classical-map semantics is claimed.

The Rz and controlled-Rz rules preserve both admission and the complete quantitative bounds.
They do not assert zero error. `ShorMulFinalCopyEntryTransport` applies the generic rule to the
actual final CCX copy, giving `conditions_congr` and `conditions_at_values` by short applications.
Both modules are imported/registered in the aggregate, for eight new transport exports.

### Failed shortcut and precise next step

A scratch attempt to identify the old modular admission proposition with the new one by
`qppm_kernel_rfl` failed even at literal entries. Do not assume definitional equality of those
propositions. A separate attempt to flatten all new callee conditions was deliberately stopped
after more than 350 CPU seconds without a result; this is neither acceptance nor a counterexample.
Neither diagnostic declaration was added to the repository.

Next, extend evaluated-entry transport through composed callees and loop binders. The current
primitive rule fixes the environment: transporting from the older canonical `parameters`
environment additionally needs proved agreement on source reads and stable entry evaluation
under bound variables. `FormalRV.QParam.EmbedMap.eval_cons_notFree` already handles the latter
expression fact; reuse it. Then cite the existing callee admissions at each outer-loop entry.
Do not replace that task with another unbounded expansion of the entire generated condition tree.

Full loop physical admission, remaining argument specializations, shifted MCP, whole-program
specification/error-budget composition, and broader proof migration remain open. The saved
whole-Shor `.qppm` correctness theorem still does not exist; coverage remains **8/10**.
No quantum algorithm was re-proved, no existing statement was weakened, and no further legacy
file was deleted: the older admission proofs are still needed for the upcoming transport.


## 48. User priority: close concrete Shor before further infrastructure refactoring

The user explicitly redirected the work: finish Shor as soon as possible; defer broad
infrastructure refactoring until more concrete examples are fully correct. This supersedes
section 47's recommendation to prioritize general composite admission transport. Keep the
existing compiler theorem and semantic requirements, and use concrete Shor-specific proofs
where they are the shortest sound route. Do not add general interfaces merely for future reuse.
The completion criterion remains the checked saved-artifact Shor QParamSpecPPM theorem,
including physical admission and the full error budget; helper/export counts are not completion.

The first focused attempt is `shor-physical-direct.lean` in the existing refactor scratch folder.
It targets the actual `ShorMultiplicationCertifiedLoop.generated` admission under explicit
source-wire separation and total ancilla/record capacity bounds. It reuses
`record_interval_fits`, bounds each iteration by monotonicity of multiplication, and invokes
the existing concrete condition-discharge tactic. This paragraph records the priority and
attempt only; acceptance must be read from the resulting check and aggregate validation.

## 49. Concrete loop views and the complete quantitative bound

`ShorMultiplicationConcrete.lean` exposes the actual generated multiplication loop through
named counted/iteration bodies and entry expressions. `conditions_view` identifies its explicit
condition formula with the real `ShorMultiplicationCertifiedLoop.generated` draft. `bounds_view`
identifies the corresponding full loop recurrence; `bounds_exact` applies the already-proved
modular-callee bound and `Bounds.loop_exact`. Thus the actual multiplication loop adds zero
compiler error and preserves unit amplification. No source error is removed by this theorem.

All three gates passed the isolated kernel/verification check in
`C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence/`
`shor-concrete-bounds-1.log`: exit 0, standard axioms only, peak 6,811,197,440 bytes, no memory
stops. The module is imported and registered in `CertifiedCompilerContracts`. Full aggregate
validation is PENDING as of this paragraph: target snapshot completed with 1,134 inputs,
1,095 modules, 24 stamped readers and no unresolved inputs; `contracts-12.build.log` is running.
The previous accepted contracts11 evidence is preserved in `evidence-entry-transport-11/`.

Full loop physical admission remains OPEN. The original direct/expose/early-readonly attempts
were stopped without acceptance. The attempt using the new concrete view,
`shor-concrete-admission-1.log`, was also deliberately stopped after 323.1875 CPU seconds,
without a result (peak 6,798,684,160 bytes). These are performance diagnostics, not accepted
proofs or counterexamples. Do not infer a specific slow phase from their empty logs.

Next prepared checks, both SCRATCH and not yet checked, import the new module and therefore
must wait for the aggregate build to finish:
- `shor-concrete-body-boundaries.lean`: the actual iteration body's lower/upper record bounds.
- `shor-concrete-body-admission.lean`: only the actual iteration body's physical admission,
  with stage logging to `body-stage.txt` before/after syntax exposure, splitting, syntactic
  read-only discharge, and scalar preparation. This narrows the previous broad attempt and
  records where execution reaches; a stage marker is not proof acceptance.

The saved whole-Shor correctness statement still does not exist. Physical admission, remaining
multiplication argument instances and shifted MCP composition, then saved-artifact specification
and approximation composition remain open. Saved full-spec coverage is still 8/10.
General infrastructure refactoring/cleanup remains deferred per the user's instruction.


## 50. Source/control-elimination boundary must also close

The source-spec endpoint `ShorSourceRow.shor_source_spec` takes `SourceAt shGadgets ...
shProgC`; the current retained-call compiler route takes `shGadgetsCtl` and
`shProgCtrlFree`. These are different compiler stages. Final assembly must prove the
control-elimination semantic bridge, including the copied controls and clean scratch wires,
before applying the existing source row. The original source row remains proved, but it
is not by itself a proof of the transformed source used by the new certificates.

Repository-wide reference search for `ctrlOneG`, `elimCtrlG`, and `ctlClose` found the
pass definitions, finite regression checks, successful-compilation checks, and cost pins;
no semantic bridge for the actual call-preserving pass was located. `CtrlElim` has
proved call-free control rules, and `Audit/Vanilla/ControlMatrixLift` has the matrix
semantics of `Com.control?`; these are reuse candidates, not an already assembled
whole-pass theorem. Do not infer that classical finite checks prove quantum equivalence.

The aggregate contracts12 build is still running. The two current diagnostic checks
(`shor-body-diagnostic-current-1.log` and `shor-boundaries-diagnostic-current-1.log`)
both exited before elaboration because `RzTruncationPacket.olean` was temporarily
missing during rebuilding. Neither result is a proof failure or acceptance.

`ShorControlCopy.lean` now contains ten locally checked gates supporting that bridge.
The off-diagonal copy/uncompute rule reuses `ControlLift.outerRelabel_control?` with its
phase-sensitive `Relabels` premise. The single-scratch quantum rule reuses
`CtrlElim.applyNat_ctrlAnc1`; operand validity, control freshness and target well-typedness
are derived from gate well-typedness and width bounds. A combined copy/scratch rule
also passes. Evidence: `shor-control-combined-2.log`, exit 0, peak 2,161,790,976 bytes,
no stops, standard axioms only. This module is not yet registered in the aggregate,
which is still running contracts12. Actual Shor callee/twin pins and call composition
remain required: these local rules alone do not establish the whole source bridge.


## 51. Parsed control leaves and a larger expansion bridge

`ShorControlLocal.lean` connects MAJ, UMA, MAJinv and qubitSwap from the actual parsed
original/twin environments to the existing single-scratch compiler and actual `toBaseCom`.
It also proves `local_execution`, reusing SourceExecution and RowClose's fold laws, for
the arithmetic fragment including all three loop constructors and parameter branches.
Checks: `shor-control-parsed-quantum-3.log` and `shor-control-local-execution-1.log`, both
exit 0; peaks 2,372,734,976 and 2,359,234,560 bytes, no stops. Together with
ShorControlCopy this remains unregistered while contracts12 is running.

A larger bridge passed in SCRATCH: `shor-control-expanded-pin-2.log`, exit 0, peak
2,492,284,928 bytes. For modMulConst, the whole symbolic expanded controlled twin
is exactly `Circ.ctrlOne` applied to the expanded original. Both symbolic expansions
are proved equal to the actual canonical elaborations at fuel 64 for every environment.
Thus the expansion used by this proof is checked against the canonical semantics,
including parameter substitution; no capture-freedom convention is assumed.

The extension to modMulInPlace and encodeAdapter, and their quantum assembly, is
currently being checked in scratch. Do not count it before full-file acceptance.
The source/control bridge for the whole program, concrete multiplication admission,
MCP placement/call composition and final saved error-budget composition are still open.
Saved whole-program Shor coverage remains 8/10.


## 52. Actual MCP control elimination and emitted loop cell checked

ShorControlExpanded now covers modMulConst, modMulInPlace and encodeAdapter; canonical
execution pins check both original and controlled expanded bodies for every environment.
ShorControlMCP proves the coherent copy/control/uncompute composition. ShorControlMCPParsed
connects that sequence to the real parsed MCP and its emitted twin; ShorControlIdentification
reuses the existing original arithmetic gate theorems. No multiplication algorithm was reproved.

ShorControlMCPQuantum.controlled_body closes the actual callee quantum equivalence,
including derived wire typing and control compilation, with three clean auxiliary wires explicit.
Evidence: shor-control-mcp-quantum-1.log, exit 0, peak 2,978,758,656 bytes.
ShorControlStep.copied_quantum closes the outer external control copy with four clean wires.
Evidence: shor-control-step-1.log, exit 0, peak 2,154,876,928 bytes.
ShorControlCell.quantum connects this to the actual elimCtrlG output of shModCell,
including its canonical execution at fuel 68 and the real per-trip power arguments.
Evidence: shor-control-cell-2.log, exit 0, peak 2,517,434,368 bytes.
The first cell pin failed because envJ contains 0+k whereas the literal RHS used k;
the accepted pin exposes the raw environment then proves Nat.zero_add separately.

All evidence is under SCRATCH/evidence; standard axioms only, no memory stops.
The main import split of these new modules is still unregistered and unbuilt while contracts12
runs. Their combined scratch sources are checked; this is not aggregate acceptance.
A private frozen ControlProven.olean cache, checked with exit 0, avoids repeating large pins
in each focused check. Cache source hash: evidence/control-cache-source.json.

Next: extend cell equality through the symbolic loop, apply it after nparH, and transfer the
original source specifications. Concrete multiplication PPM admission, remaining argument
instances, shifted MCP placement and final saved artifact/error composition still remain.
Whole-Shor .qppm correctness is still open; saved full-spec coverage remains 8/10.


## 53. Whole source/control semantic bridge and both source columns locally closed

ShorControlLoop proves preservation of the four clean borrowed wires and quantum equality
through a symbolic number of iterations; its superposition rule keeps all off-diagonal terms.
ShorControlActualLoop connects the actual emitted cells and canonical fuel-69 execution to
that rule and proves equality after the actual Hadamard input preparation. No algorithm proof
is repeated. Evidence: shor-control-loop-1.log and shor-control-actual-loop-1.log, exit 0,
peaks 2,171,543,552 and 2,543,214,592 bytes.

ShorControlProgram.bridge closes the actual whole-program source/control boundary at fuel 71.
It checks the transformed program shape and equality of the untouched head/tail elaborations
under the two real gadget environments, then composes the loop equality. It produces the
original source command and proves equal outputs on Shor's specified input.
Evidence: shor-control-program-1.log, exit 0, peak 2,373,591,040 bytes.

ShorControlColumns.columns now derives BOTH parsed source columns for shProgCtrlFree under
shGadgetsCtl from ShorSourceRow.shor_source_columns. The compiler-borrowed-wire fit obligation
m+(4*bits+6)<dim stays explicit, as do the original source parameter and specification-fuel
premises. The proof decodes the actual input under every r binder, then transports the
quantum and outcome columns. Evidence: shor-control-columns-1.log, exit 0,
peak 2,375,426,048 bytes; all new files have lines shorter than 100 characters.

These are complete scratch-file acceptances with standard axioms and no memory stops.
The main import splits remain UNREGISTERED and unbuilt while contracts12 is still live.
The final saved .qppm target theorem is still open. Do not equate this source-side milestone
with whole-target closure. Target physical admission, multiplication argument instances,
shifted MCP assembly, and final target/error composition remain outstanding. Coverage: 8/10.


## 54. Source-control module split and saved transport conditions checked

All 15 original ShorControl modules through Fuel compile separately with their real imports:
99 required clean exports, no rejected or missing gates, peak 2,734,628,864 bytes.
Evidence: SCRATCH/evidence-control-split/ShorControlContracts.checks.json.
The broad baseline snapshot has five unrelated concurrent edits (FormalRV.lean and four
CompilerExport fixtures); the actual 591-input reachable ShorControlContracts closure has
zero source mismatches. See reachable-source-check.json. This is separate Lean module
checking with warm dependencies, not acceptance of the still-running contracts12 aggregate.

ShorControlBudget proves both source columns under the actual supplied synthEps context.
ShorSavedInputs proves the saved error annotation well formed, its binder-context reading,
postcondition wire bounds, initial clean compiler pool, and exact-source transport Inputs
from the explicit numeric pool bounds and epsilon <= phaseError. These are six transport
side-condition gates, not an assertion that a whole generated Shor packet already exists.
Both main modules compile separately: ShorControlBudget-split-3.log (5 gates, exit 0,
peak 2,325,524,480 bytes); ShorSavedInputs-split-3.log (6 gates, exit 0,
peak 2,213,048,320 bytes). Combined scratch shor-saved-inputs-3.log also exited 0.
No algorithm was reproved and the synthesis error is retained.

The fully automatic recursive multiplication probe was rejected by the kernel; it is not
a certificate and was not integrated. Log: shor-recursive-multiplication-probe-1.log.
Do not treat this as a diagnosed semantic refusal; the failed isSome=true pin alone does
not identify which frontend check failed. Continue the established cached-callee route.

Whole-Shor saved .qppm correctness remains OPEN; coverage remains 8/10.


## 55. Saved probability-budget transport inputs checked

ShorSavedOutcomes.lean supplies the exact saved conservative probability expression,
its well-formedness, actual record-read bounds, event-width fit, and the complete
ScopedOutcomeTransport.Inputs proposition from the compiler error <= phaseError.
It uses OutcomeBudget.conservative_probability_budget, which derives normalization
from the parsed basis writer; no normalized-input hypothesis is introduced.
Evidence: shor-saved-outcomes-3.log, exit 0, six clean exports, peak 2,233,163,776 bytes.
The main file is byte-identical to the accepted scratch file and imports real main modules.

Address trap: blockCtx.recBase is rec+m, not rec. The parsed source qWidth is rec+m;
its classical event c[0,m) therefore reads physical wires [rec+m,rec+2*m).
The outcome retention premise must be rec+m+m <= D. The earlier scratch bound
rec+m <= D was insufficient and never accepted. Quantum post-wires still only need
rec+m <= D. The existing shor_blockCtx_recBase theorem supplies this fact.

contracts12 is being paused after its current ShorCondSubSuffix worker completes, to
stop the broad rebuild from continuously removing dependencies needed by focused tests.
This is an incomplete regression attempt, not a passed build. Resume focused concrete
multiplication checks with the stable cache, then snapshot/rebuild the final target.
Whole-Shor saved target correctness remains open.

## 56. Stable focused checks and compiler-rendered candidate

The contracts12 aggregate was deliberately stopped at 4337/4505, exit -1; it did not pass.
The previous validator report remains contracts11 evidence. An identical-source suffix cache
was recovered from the isolated approximation workspace; suffix-cache-recovery.json records
its hash. ConcreteProven then passed all three gates, exit 0, peak 6,658,359,296 bytes.
This supersedes section 55's planned wait for the suffix worker.

Direct syntax pins for the old saved artifact FAILED (shor-saved-syntax-1.log). Diagnostic
comparison found 24 root differences and gadget differences, largely syndrome labels.
Do not assume these are semantically irrelevant. The saved main artifact remains untouched.
Shor-current-candidate.qppm in SCRATCH is rendered from the current compiler root/library;
round-trip checks preserve every parsed spec block. Candidate root/library kernel pins both
pass: shor-candidate-syntax-1.log, exit 0, peak 2,682,712,064 bytes. This proves candidate
syntax provenance, not its execution correctness. Preserve the original code/witness prefix
if integrating it: QppmFile rendering does not retain those leading metadata lines.

The automatic frontend has no descending-loop case. ShorDescendingCache reuses the existing
checked backward UMA/majority certificates through exact typed request matching. Its five
gates pass, exit 0, peak 2,672,062,464 bytes (shor-descending-cache-1.log). The cached recursive
multiplication probe is still running; no whole multiplier acceptance is claimed.
Concrete boundary attempt 1 failed on redundant tactics, not an accepted proof; attempt 2
and the body-admission check are running. Whole-Shor correctness remains OPEN, 8/10.

## 57. Concrete boundaries and typed descending-cache progress

ConcreteBoundariesFixed passed all three gates, exit 0, in concrete-boundaries-4.log;
peak 5,775,286,272 bytes. Main ShorMultiplicationConcreteBoundaries.lean has the same
proof bodies with the main Concrete import (the import split still needs checking).
The record stride is 2868*bits+189, and iteration w's endpoints are
R+(2868*bits+189)*w and R+(2868*bits+189)*(w+1). The upper endpoint needed reduction
of the final CCX's preparationCount; arithmetic alone left that closed constant opaque.

The original descending cache compared a full catalog key including the physical record
map. Symbolic placement values in that map can prevent definitional evaluation of the
comparison. ShorDescendingTypedCache checks callee source/target syntax and fuel only;
its result type fixes the exact incoming offset/site/record/map. Both gates passed,
exit 0, shor-descending-typed-cache-1.log, peak 2,720,288,768 bytes. Main copy is identical.

With the old cache, UMA, MAJ and adder passed as isolated components (exit 0,
shor-recursive-leaves-2.log). Inverse MAJ and exposed comparison CCX also passed alone
(exit 0, shor-recursive-comparison-leaves-1.log). Comparison and controlled comparison
failed with that cache, then BOTH passed with the typed cache (exit 0,
shor-typed-comparison-parents-1.log, peak 4,049,592,320 bytes).

The complete automatic multiplier with typed cache at fuel 71/256 hit Lean's 8000 MB
limit (shor-typed-multiplication-1.log, exit 1, observed peak 8,385,912,832 bytes).
It is NOT accepted. Reuse larger checked callee components to avoid recomputation.
The physical-admission attempt split into 590 goals but remains in syntax preparation;
a telemetry version is running to locate that cost. The original syntax-first admission
was deliberately stopped, exit -1. Whole saved Shor remains OPEN, coverage 8/10.

## 58. Certificate reuse and physical-admission checks in progress

ShorMultiplicationConcrete now passes under its actual repository module name:
shor-concrete-main-split-1.log, exit 0, three clean gates, peak 6,832,685,056 bytes.
Its exact object was published into the warm workspace only where no object existed.
The boundary module's first split attempt failed because that object was not yet published;
this was an import failure, not a proof failure. Attempt 2 is running.

Further scratch cache checks passed: ShorDescendingSmallCache (2 gates),
ShorMaskedTypedCache (6 gates), and ShorConstantTypedCache (6 gates, exit 0,
peak 2,571,808,768 bytes). These are component checks, not whole-multiplier acceptance.
The complete masked-cache frontend exceeded 8000 MB. The materialized-certificate attempt
also exceeded the 8 GiB worker limit and was stopped (exit -1). Neither is accepted.
Use the existing ShorMultiplicationCertifiedLoop certificate instead of repeating those runs.

Physical admission: the generated body splits into 590 obligations (320 equalities,
270 inequalities). Unrestricted syntax exposure and elaborator-level iff splitting were
slow. Scratch ConcreteAdmissionStatic first discharges Bool/list static equalities,
then simplifies placements; it reaches 325 goals. ConcreteAdmissionReuseKernel reuses
ShorMultiplicationModular.conditions and splits conjunctions using kernel WHNF before
building and_congr proofs. It cancels shared conditions and reaches 97 transport goals.
Neither complete admission proof is accepted yet. ShorSharedReduction uses Meta WHNF
for shared exposure; all produced proofs remain kernel checked. It is scratch-only.
ConcretePitch is checking generic site/record stride evaluation lemmas so later proofs
can rewrite those expressions once instead of repeatedly expanding compiler metadata.

Whole saved Shor remains OPEN, coverage 8/10. The main .qppm artifact is unchanged.

## 59. Main loop boundaries, strides and entry formulas accepted

Original-name split checks now pass for ShorMultiplicationConcreteBoundaries
(shor-concrete-boundaries-main-split-2.log, 3 gates, exit 0, peak 6,155,677,696 bytes),
ShorMultiplicationStrides (2 gates, exit 0, peak 4,579,946,496 bytes), and
ShorMultiplicationEntries (3 gates, exit 0, peak 4,294,549,504 bytes).
These are main files with main imports. Their exact objects were published to absent warm
object paths without overwriting existing different objects. They are focused acceptance,
not a new aggregate regression or whole-Shor acceptance.

The generic stride formulas hold for every VarEnv, not just the top-level parameter list.
The site entry is kernel-equal to mul (var "w") sitePitch; its evaluation and the record
entry evaluation follow from those generic stride formulas. This avoids re-expanding the
compiler just to evaluate an entry under an inner-loop environment.

Another performance trap: unfolding ScopedCalls.addIndex and mulIndex exposes matches on
large symbolic site expressions. Use their EXISTING addIndex_eval and mulIndex_eval
lemmas in arithmetic proofs. They were already available in QParamPPM/ScopedCalls.lean.
The trace stalled at goal 5 of 97: a quantified masked-preparation layout condition, not
an algorithm-correctness obligation. Scalar-first elaborator rfl timed out at 3,000,000
heartbeats. ConcreteAdmissionReuseQuantified failed because simplification had turned some
iffs into plain propositions; a second iff splitter must skip those. Neither passed.

Current best scratch check is ConcreteAdmissionReuseEntries.lean, log
concrete-admission-reuse-entries-3.log. It imports main ShorMultiplicationEntries,
uses evaluated index lemmas, and constructs forall congruence terms explicitly to avoid
large elaborator comparisons. It reached 283 individual transport goals. Check its final
exit before claiming admission. MaskedLayoutScalars.lean is testing small masked-cell
interval and stride lemmas to avoid unfolding its allocator in each remaining goal.
The main .qppm theorem is still OPEN, coverage 8/10.

## 60. Small instance layout formulas and bounded transport checks

ShorMaskedInstanceScalars and ShorConstantInstanceScalars are new main modules importing
only their respective InstanceConditions modules. Each passes five clean gates under its
original module name (exit 0). Peaks: 2,642,857,984 and 2,568,732,672 bytes, respectively.
They expose branch record endpoints, layout record stride, and inner site/record entry
values for arbitrary operands and entries. Masked preparation uses 21 sites/63 records;
constant preparation uses 3 sites/9 records. These are allocator facts, not new algorithm
proofs. branch_upper_eval needed the existing merged_cell theorem before reducing the
allocator; raw definitional reflexivity alone was not sufficient.

All six focused main modules from sections 58–60 (21 gates) have source-hash matching
main/private copies and successful whole-file logs recorded in
SCRATCH/evidence/loop-formulas-main-checks.json. This deliberately does not claim an
aggregate regression or a fresh source match for the entire dependency closure.

ConcreteAdmissionReuseEntries attempt 3 timed out (exit 1). Its trailing ACCEPTS line
with axioms [] is NOT acceptance: the file failed. Always use the complete file result.
ConcreteAdmissionReuseSummaries was stopped at arithmetic goal 30/283, exit -1.
The current scratch check is ConcreteAdmissionReuseBounded, attempt 2. It uses the actual
main imports and the new scalar lemmas. Each arithmetic attempt has a small heartbeat
budget; failed attempts restore their goal state and retain the obligation. Catching these
requires tryCatchRuntimeEx, since ordinary Lean try/catch intentionally excludes heartbeat
exceptions. Attempt 1 failed for that reason. Remaining goals are written to
remaining-transport.txt before syntax exposure, and arithmetic-bounded-trace.txt tracks
progress. Attempt 2 was past goal 161/283 at this note; inspect final exit status.
Whole-Shor remains OPEN and the main .qppm file remains unchanged.

## 61. Preparation exits accepted; transport simplifier diagnosis

ShorPreparationPitch (2 gates), ShorPreparationExits (11 gates), and
ShorPreparationChecks (2 gates) pass their original-name whole-file checks, exit 0.
The focused evidence manifest loop-formulas-main-checks.json now records nine modules,
36 gates, matching main/private source hashes. This remains focused validation only.
The new lemmas give constant preparation strides, actual next-site and next-record
values, and physical cell checks without unfolding dependent packet records.

Confirmed tactic trap: `ring_nf; omega` fails if ring_nf already closes a goal, and an
outer try restores the original goal. Use `ring_nf <;> omega`. The isolated
TransportArithmeticSmoke check passes and demonstrates the failure with fail_if_success.
Bounded attempt 2 therefore did not cancel the goals it appeared to simplify.
Roundtrip attempt 2, with the corrected sequencing, left 200 residual goals; it was
stopped during syntax exposure, not accepted. Preparation attempt 1 was also stopped.

Staged attempt 1 was stopped while simplifying 274 split transport goals, after more
than 470 CPU seconds. Its successor ConcreteAdmissionReuseTargeted removes needless
simplification of every local hypothesis and traces each goal. Neither body_admission
nor physical_admission is accepted yet. The latter's planned assembly is in
SCRATCH/shor-concrete-loop-admission-tail.lean and is not a checked theorem.
Whole saved Shor remains OPEN. No saved .qppm correctness theorem is claimed here.

## 62. Targeted scalar dispatch; reject misleading diagnostic counts

Targeted attempt 1 stopped at simplification goal 203/274. Limited attempt 1 completed
its diagnostic pass with 193 residuals and exited 1 (unproved goals), peak 2,939,617,280.
Its remaining-limited.txt records the actual unresolved expressions. A cell-check lemma
and entry formulas solve isolated examples (TransportCellSmoke, TransportDispatchSmoke,
TransportEntryDispatchSmoke, all exit 0). ShorScalarDispatchComplete is a SCRATCH-only
syntax-directed application of existing proved scalar lemmas; its smoke tests require
syntactically reflexive outputs for branch-lower and layout-pitch rewrites, and pass.
No custom axioms or semantic assumptions are introduced by this experiment.

Protected attempt 1's apparent 97/84 residual count is INVALID: a global namespace open
made the selective `open ShorMultiplicationMasked (parameters)` ambiguous. Lean recovered
the unresolved identifier with internal placeholders in the theorem statement. No file
acceptance was claimed, but the goal-count progress was misleading and was retracted.
Strict attempt 1 detects these recovered errors immediately at each stage and its clean
verifier rejects the theorem. Strict attempt 2 moves the namespace open into the helper
namespace, retains the hasSorry stage guard and disables tactic/term recovery in bounded
attempts. It also protects the named site/record entry and stride expressions during
compiler projection exposure. Check its complete exit status before using anything.

All of these whole body-admission attempts are still scratch experiments. No new main
admission theorem has been accepted, no saved .qppm theorem has been written, and whole
Shor remains OPEN. Keep accepted scalar smoke tests distinct from full admission.

## 63. Carry scalar and physical-check transfer modules accepted

New main ShorMultiplicationCarryScalars has seven clean gates, original-name full-file
exit 0 (shor-carry-scalars-main-split-1.log), peak 3,341,832,192 bytes. The arbitrary-entry
ascending/descending strides are 103 sites and 309 records; preparation_count is 103.
New main ShorMultiplicationCarryTransport has two clean gates, original-name full-file
exit 0 (shor-carry-transport-main-split-2.log), peak 2,253,430,784 bytes. Its check_transport
proves the physical checker agrees under the actual generated and previous multiplication
environments, for every carry kind. This reuses the old physical checks, not algorithm proofs.
The first scratch transport attempt accidentally resolved the carry namespace's shorter
parameters definition; fully qualifying ShorMultiplicationMasked.parameters fixed it.

Both accepted main/private sources match by hash, both warm object publications checked
for an absent or identical destination. The focused manifest now records 11 modules and
45 gates. This is not aggregate validation, and whole Shor remains OPEN.

Strict admission attempt 2 was deliberately stopped during exposure of goal 22/206:
exposing Circ terms was expanding the carry body while only its scalar count was needed.
The current ConcreteAdmissionReuseCarry scratch experiment preserves Circ during exposure,
uses the accepted carry count/stride/check-transport lemmas through ShorScalarDispatchCarry,
and retains error-recovery guards. It omits an unhelpful initial arithmetic pass and repeats
scalar simplification after new rewrites. Check the complete log and exit status; no admission
or saved whole-target theorem is accepted at this note.

## 64. Carry exits accepted; bounded projection pass finishes

ShorMultiplicationCarryExits is a new main module, five clean gates, original-name
whole-file exit 0 (shor-carry-exits-main-split-1.log), peak 3,258,523,648 bytes.
It proves the actual carry scope cursor is 103 successive addIndex-one steps, then
reuses preparation_advance_eval for its numeric exit. Direct kernel reflexivity for
site evaluation failed because addIndex inspects a symbolic site; the syntax equation
plus the existing evaluator lemma closes it. Record exit and interval endpoints also
pass. Scratch predecessor attempt 1 failed, so its three trailing ACCEPTS lines were
not a whole-file acceptance; attempt 2 passes all five.

The main/private source hashes match and the warm publication is absent-or-identical
only. The focused manifest now records 12 modules, 50 gates; still no aggregate check.

ShorScalarDispatchExits is a checked scratch tactic module importing only actual main
modules. It applies existing proved scalar equations via their explicit syntax arguments.
ConcreteAdmissionReuseBoundedProjection (log concrete-admission-reuse-projection-1.log)
uses it and bounds each projection-normalization attempt. Timed-out goals remain intact.
Unlike previous variants, it preserves Circ terms, does not normalize every hypothesis,
and retains the no-recovered-error stage guards. Its projection pass completed all
217 goals and the scalar/arithmetic passes are running. No body_admission or whole saved
Shor theorem has yet been accepted. Inspect the complete exit status before claiming either.

## 65. Admission remains open; isolate residual conditions for faster checking

The projection/applied/opaque/evaluated whole-admission variants did not close the
body. Evaluated1 reaches 120 unresolved goals after its final reflexivity pass.
A trailing verifier line in any failed file must not be counted as acceptance.
No coverage change: the saved target theorem and full physical admission remain open.

Two scratch facts/tools pass whole-file checks:
- ShorCarrySummaryPitch: summary record pitch is 309 for every carry kind, site,
  bound and environment. Log shor-carry-summary-pitch-1.log, one clean gate, exit 0,
  peak 2,703,618,048 bytes. Not yet published as a main module.
- ShorScalarDispatchKernel: focused scalar evaluator smoke checks pass in attempt 3,
  peak 2,181,226,496 bytes. Use kernel reduction to expose structure/GExpr constructors,
  not to evaluate symbolic Nat arithmetic: unrestricted kernel WHNF on the latter
  expands arithmetic into recursors. Extract the projection then use evaluator lemmas.

CaptureConditions.lean is a scratch debugging command, checked on a small example
(capture-conditions-7.log, exit 0). It saves each unresolved proposition as a definition,
then creates a kernel-checked assembly theorem conditional on ALL those propositions.
It creates no axioms and no admission claim. It rejects residual metavariables and
sorry terms. This allows subsequent condition proofs to avoid rerunning expensive
compiler reduction; final admission still requires every captured condition proved.

ShorCapturedAdmission.lean is running (session 78681, own Lean worker 37724), log
shor-captured-admission-1.log. It imports the accepted summary-pitch scalar dispatcher,
uses the existing modular conditions theorem, and retains strict no-error-recovery
and hasSorry checks. Output ShorCapturedAdmission.olean will be useful only after
whole-file exit 0. Trace files in scratch root use captured-stage / captured-trace.
The previous Evaluated1 run is session 27327; its proof is unaccepted.

## 66. Kernel catches scratch conjunction-glue bug; no captured admission accepted

ShorCapturedAdmission attempt 1 exits 1, peak 4,430,032,896 bytes. Although it
reached 111 residual conditions, the conditional assembly failed kernel checking:
shorSplitIff applied and_congr's four proposition parameters in the wrong order.
It used [a0,a1,b0,b1], but and_congr expects [a0,b0,a1,b1]. The residual goals
were the intended pairs; the assembly term was invalid. The verifier then rejected
Lean's failed-declaration placeholder as a disallowed axiom. Neither the failed
assembly nor its printed residual count is proof acceptance. The accepted main
scalar lemmas do not use this scratch splitter.

ShorRawCapturedAdmission.lean corrects the argument order and adds an asymmetric
conjunction smoke test. It captures immediately after the initial split (before the
expensive normalizer passes), so individual condition checking can be incremental.
Running session 6855, log shor-raw-captured-admission-1.log. Full-file exit 0 and its
clean gate are still required before using the object. This is a conditional proof
artifact for debugging, never a substitute for discharging the conditions.

Other scratch results: ShorScalarDispatchKernel attempt 4 passes after its test
syntax was renamed to coexist with the prior dispatcher. Combined import attempt 2
passes. ShorScalarDispatchBounded attempt 2 passes; it bounds each scalar rewrite
individually, preserving successful sibling simplifications. SolveCapturedCondition
attempt 2 passes: it registers a theorem only when no goals remain, uses the clean
verifier, and its negative False test leaves no declaration. A whole-body endpoint
probe was stopped deliberately after about 200 CPU seconds (exit -1), not accepted.

The normalization identity probe returns false for both Shor's emitted and resolved
root, and lists 22 raw gadget bodies changed by railNorm. Do not skip normalization
transport on an assumed identity. The saved .qppm is still unchanged and unproved.

## 67. Corrected conditional assembly accepted; masked loop obligation closed

ShorRawCapturedAdmission passes whole-file checking, exit 0, clean gate for
ShorRawResidual.assemble, peak 5,933,412,352 bytes. Its 113 explicit proposition
arguments are still obligations, not assumptions in a final Shor theorem. It
mechanically assembles them with the existing modular-admission proof. This is a
scratch cache for incremental proof work, not whole-program coverage.

ShorRawResidualPass1 attempt 3 passes the file with four accepted proofs:
ShorRawSolved.condition_0 through condition_3. Condition 4 timed out and was NOT
registered. The scratch solver registers a declaration only after all goals close;
negative tests explicitly check this. raw_first_condition is an independent simple
proof of condition 0 by the existing record_entry_eval lemma (exit 0), not a fifth
unique obligation.

The loop-domain splitter now permits definitionally equal domains, checked by
reduced_split_smoke (exit 0, no axioms). ShorRawConditionFourShallow then discharges
ALL 18 leaves of condition 4, whole-file exit 0, clean verifier, peak 2,602,045,440.
The key was unfolding recordStart/ancStart ONCE, without weak-head evaluating the
resulting Nat addition before applying the already-proved run-cursor equations.
The prior leafwise variant retained three cursor comparisons; the shallow variant
closes them. Thus the accepted unique condition indices currently are 0,1,2,3,4.

ShorShallowConditions.lean packages that exact checked method in scratch. Every leaf
has its own bounded attempt. ShorRawConditions25To54 is currently checking with it
(session 19078, shor-raw-conditions25to54-1.log). The earlier 5..24 batch uses the prior
method and is still in checking (session 97414, worker 16308, log
shor-raw-conditions5to24-2.log); do not count any exports until full-file exit 0.
Its memory was stable around 5.1 GB at the latest observation. Do not kill others'
Lean workers.

ShorRawResidualInventory attempt 3 exits 0 and writes raw-conditions.txt in scratch.
pp.maxDepth is not a valid registered Lean option: inventory attempt 2 failed for
that option despite writing a diagnostic text file. The final attempt removes it.
Normalization probe refinement: measNorm leaves the root unchanged; only raw gadget
measurePhase changes under measNorm. railNorm still changes the root and 22 gadgets.
Full saved target semantics, physical admission and saved .qppm proof remain open.

## 68. Incremental condition bank: 30 checked; allocation expansion remains local work

Both old condition batches completed: shor-raw-conditions5to24-2.log exits 0
with 15 registered proofs; shor-raw-conditions25to54-1.log exits 0 with seven.
The former emitted a diagnostic PANIC while formatting a failed attempt. All
accepted exports were subsequently checked again in ShorAcceptedConditions:
shor-accepted-conditions-1.log exits 0 with 28 clean gates and no diagnostic panic.
The unique indices there are 0..12,14..18,22,23,26,32,33,36,37,41,42,43.
Condition 26 uses the newer single-step GExpr unfolding dispatcher.

Printing lazy exception messages was expensive and triggered Lean's suggestion
machinery. SolveConditionsQuiet reports OPEN without rendering that exception;
it still refuses registration unless all goals close, no metavariables/sorry
remain, and the clean verifier accepts the resulting theorem. Residual goal
texts are written separately. Failed attempts do not create proof declarations.

ShorScalarDispatchFields attempt 3 passes. Its capacity sf/tf projection reduction
is restricted to those fields: generic Nat-valued projection reduction caused
recursion in smoke checks in attempts 1 and 2. ShorFieldFocused passes with two
additional clean proofs, conditions 28 and 55 (peak 2,583,056,384 bytes). Total
independently checked unique conditions: 30 of the 113 captured conditions.
This is a local admission-condition count, NOT a whole-Shor completion percentage.

Running scratch checks: ShorHeadBatch0 (session 68010), ShorHeadBatch55
(session 62498), and ShorPriorScalars (session 1260). The first two retain
small or timed-out residuals under head-residuals. Do not count interim progress
or empty residual files until the complete file exits 0 and its gates pass.
ShorFieldConditions packages the checked capacity-field dispatcher for follow-ups.
The final saved .qppm theorem, full physical admission, and aggregate validation
remain open. The saved artifact has not been changed.

## 69. Fifty-one captured conditions checked; concrete evaluator gaps isolated

ShorHeadBatch0 completes with exit 0, 18 new clean proofs, peak 4,439,785,472 bytes.
Its accepted indices are 13,19,20,21,24,25,27,29,30,34,38,39,40,44,45,48,49,54.
ShorFastFocused completes with exit 0 and condition 86 accepted; condition 69 remains
OPEN. ShorPriorFocused completes with exit 0 and conditions 31 and 35 accepted;
condition 58 retains four leaves, condition 63 three leaves. Total unique accepted
conditions across all completed banks is 51. Of indices 0..54, only 46,47,50,51,52,53
remain. This is not whole-program coverage; the saved target theorem remains OPEN.

New scratch allocation summaries all pass full-file checks and clean gates:
- ShorPriorScalarHead: subtract prior site/record advances are 460*bits+21 and
  1380*bits+63. Two gates, peak 3,050,586,112 bytes.
- ShorComparisonScalarHead: comparison prior and exposed copy site/record advances.
  Four gates, peak 2,994,417,664 bytes.
- ShorControlledScalarHead: controlled comparison prior and copy advances.
  Four gates, peak 3,053,821,952 bytes.
All support arbitrary expression entries and environments, not just one Shor input.

The failed ShorComparisonEndpoints attempt 1 exposed a missing scalar-reduction case:
ProductionDraft.Draft.hi has field index 4, whereas CitedPacketDraft.hi has index 3.
The scratch dispatcher only reduced indices 2 and 3. The unhandled ProductionDraft.run.hi
prevented the copy upper-bound proof. Do NOT count the seven printed ACCEPTS from that
failed file. ShorScalarDispatchIntervals now handles index 4 and passes its focused file.
Endpoint attempt 2 is running (session 70110). The new interval condition tactic is also
checking (session 96068); neither was counted at this checkpoint.

Shor58StepDiagnostic selected one formerly timed-out leaf at a larger heartbeat budget.
That leaf closes (empty after-goal file), but other goals were deliberately left unassigned.
The strict solver therefore reports OPEN and registers NO theorem, as required. This was a
local diagnostic only, not acceptance of condition 58. It shows a 100k per-leaf budget can
be insufficient even after summaries; the next interval tactic gives each leaf 500k.

Still running: ShorHeadBatch55 (session 62498), ShorSummaryBatch85 (session 97594).
Collect full exits and clean gates. Pending later: original body_admission assembly from
ALL 113 proofs, physical loop admission, shifted MCP/whole-program composition, saved
normalization transport, actual .qppm proof, and fresh aggregate validation. No saved
artifact change or legacy deletion was made in this incremental scratch work.

## 70. Seventy-seven conditions checked; all 36 remaining conditions have focused retries

The accepted-index list is scratch/accepted-condition-index-20260918.json. It counts only
completed exit-0 files with clean gates. Total: 77 of 113 captured conditions. This is still
only the concrete zero-entry multiplication-body admission task, not whole-Shor coverage.

Completed additional banks:
- ShorHeadBatch55: 12 new gates (56,57,59,60,61,62,64,65,66,67,80,84), exit 0,
  peak 4,182,843,392 bytes.
- ShorSummaryBatch85: eight new gates (85,89,90,91,95,103,107,108), exit 0,
  peak 3,653,722,112 bytes. Its remaining conditions were not registered.
- ShorIntervalLateBounds: six new gates (87,88,92,93,96,97), exit 0,
  peak 4,109,471,744 bytes. This uses the field-4 fix and 500k per-leaf attempts.
- ShorComparisonEndpoints attempt 2: all eight endpoint lemmas pass, exit 0,
  peak 2,578,227,200 bytes. Attempt 1 remains failed and must not be counted.

Current checked tactic: ShorIntervalConditions, using ShorScalarDispatchIntervals.
It recognizes production upper-bound field 4, preserves the prior scalar summaries,
tries trivial base-address bounds, and allows 500k per leaf. Successful leaves remain
proofs; failed leaves remain explicit obligations. Whole-file completion and gates are
still required. No partial bank output is counted.

Running in scratch:
- ShorIntervalFirstHalf, session 40650: 47,51,52,53,46,50,58,63.
- ShorIntervalMiddle, session 70578: 70,76,77,74,81,71,75,69,78,82,72,68,79,73.
- ShorIntervalFinalStage, session 42663: 104,109,110,111,112,106,105,100,99,101,102,94,98.
- ShorIntervalCondition83, session 78911: 83.
- ShorAdmissionConditionInventory, session 20111: checks the combined 77 accepted proofs.
These four proof batches cover exactly the 36 remaining indices without overlap.

The optional ShorSymbolicPrefixScalars experiment was stopped deliberately at its own
worker 26680 after about 249 CPU seconds; exit -1, peak 4,564,025,344 bytes, no accepted
proof result. Do not retry it just to complete optional helper work; concrete retries are
making progress without it.

Prepared, NOT checked: ShorBodyAdmissionFromConditions.lean and
ShorPhysicalAdmissionFromBody.lean. Before checking the former, import every successful
remaining bank into its inventory/import closure. It explicitly supplies all 113 proofs
to the already-checked conditional assembly, so missing conditions cannot be silently dropped.
The physical-loop tail still requires its own successful full-file check.

Scratch provenance caution: the name ShorScalarDispatchSummary was reused for the newer
summary dispatcher; older cached admission modules imported its earlier version. Its current
focused check passes, but this is not a claim that all cached dependency sources match.
Fresh source checks and the final target snapshot/aggregate remain required. Main proof
sources and the saved .qppm were not modified in this incremental scratch stage.

After physical admission, shifted/generic-entry MCP and whole-program composition still need
proof. The current loop certificate starts at literal-zero offset/site/record; do not infer a
shifted-callee theorem from it. Saved normalization transport and the final approximate
QParamSpecPPM artifact theorem also remain open. Coverage remains 8/10.

## 71. All 113 body conditions and physical loop admission checked (2026-09-18)

The literal-zero-entry multiplication loop now has a complete physical-admission proof in
scratch. This is not whole Shor closure. The saved `.qppm` is unchanged; whole coverage is 8/10.

Additional full-file exit-zero condition banks after section 70:
- `ShorIntervalCondition83`: condition 83; peak 3,948,400,640 bytes.
- `ShorIntervalFirstHalf`: 47,51,52,53,46,50,58,63; peak 4,854,939,648 bytes.
- `ShorIntervalMiddle`: 70,76,77,74,81,71,75,69,78,82,72,68,79,73;
  peak 5,546,319,872 bytes.
- `ShorIntervalFinalStage`: 104,109,110,111,112,106,105,100,99,101,102,94,98;
  peak 5,328,363,520 bytes.
Every listed declaration passed its clean axiom gate. The accepted index now lists every
integer 0 through 112 with no missing entries. The earlier combined 77-condition import/gate
check also finished with exit zero (`shor-admission-inventory77-1.log`).

`ShorBodyAdmissionFromConditions.lean` explicitly supplies all 113 proofs to the previously
conditional `ShorRawResidual.assemble`. Full file and clean `body_admission` gate passed:
`shor-body-admission-assembled-1.log`, peak 2,569,039,872 bytes.
`ShorPhysicalAdmissionFromBody.lean` then derives the generated loop conditions from numeric
capacity and wire-separation bounds. Full file and clean `physical_admission` gate passed:
`shor-physical-admission-1.log`, peak 2,467,467,264 bytes.
These are scratch checks, not a fresh main-source aggregate or final artifact validation.

The compiler-correctness corollary is `ShorAdmittedLoopCorrectness.lean`. Attempt 1 failed on
missing Framework names; attempt 2 hit the default recursion-depth limit. Attempt 3 has the
proper names/options and is still running at this checkpoint (session 7058). Do not count the
first two attempts or assume the third passed without its final report.

Placement progress is independent of physical admission:
- `ShorPlacedLoopPrototype.lean` attempt 2 passed its `builds` gate for arbitrary data offset
  and zero initial resource entries, peak 5,420,810,240 bytes. This uses `deriveLoop` and the
  existing callee certificate, rather than expanding the transitive gadget tree.
- `ShorPlacedLoopWidth.lean` attempt 2 passed all three gates (arbitrary-entry child width,
  the counting footprint, and bounded record width), peak 6,846,369,792 bytes. Attempt 1 failed
  on an incorrectly qualified `loopFootprint`; its partial ACCEPTS do not count.
- `ShorPlacedLoopGeneral.lean` tests arbitrary hygienic resource entries (session 30529).
- `ShorPlacedBodyCapture.lean` captures the actual body with symbolic offset/site/record
  and arbitrary record map (session 60967). Its conditional assembly, even if accepted, will
  not be physical admission until every captured condition is proved.

The automatic zero-entry assembly pipeline (session 46763) finished its first two steps and
stopped at the first corollary attempt. Do not rerun it: the first two steps already passed.
The stopped light condition-83 and symbolic-prefix experiments produced no accepted result.

Remaining: shifted/argument-instantiated enclosing calls, whole-program assembly, actual
saved normalization transport, approximate `.qppm` statement/proof and fresh source-matched
aggregate validation. The accepted root loop must not be silently treated as a general callee
instance or as a proof of all Shor. Broad refactoring remains deferred.

## 72. Admitted loop compiler theorem and abstract loop-success rule checked

`ShorAdmittedLoopCorrectness.lean` attempt 4 passed the clean `physically_compiled` gate and
whole-file exit zero (`shor-admitted-loop-correctness-4.log`, peak 2,504,011,776 bytes).
Its source/target channels are linked by the existing compiler theorem with a zero additional
compiler-error contribution and the explicit record interval. It does not prove the whole
Shor source specification or permit dropping any pre-existing approximation error.
Attempt 3 was explicitly stopped (exit -1); it is not acceptance. Factoring its semantic
witnesses and keeping `generated`/`certificate` locally irreducible made the checked proof
finish without expanding the generated certificate again.

The first two placement-general attempts were stopped, not passed. Attempt 3 exposed an
implicit-entry inference error and was rejected. Attempt 4 supplies the exact initial
scope/cursor and is currently running (session 38178). Read its final report before counting.

The generic supporting theorem `CertifiedPacket.deriveLoop_isSome` is now checked in
`ShorLoopDerivationSuccess.lean`, attempt 3, exit zero and clean gate, peak 2,209,665,024 bytes.
It consumes the existing counting footprint, loop hygiene, actual child selection, width
identity and bounded-width facts. The dependent footprint match must be split before
rewriting its equation: direct `rw` has an ill-typed motive. Option's monadic bind must also
be reduced through `Bind.bind` before rewriting the child width checks. These were proof
construction failures, not missing assumptions or counterexamples.

`ShorPlacedBodyCapture.lean` passed its conditional assembly gate and full file, peak
6,150,131,712 bytes (`shor-placed-body-capture-1.log`). It has 113 conditions for symbolic
`offset`, `site`, `record`, and an arbitrary incoming record map. No general placed-body
admission is claimed yet. Three disjoint banks use the already-working interval tactic:
- `ShorPlacedConditions0`, indices 0–37, session 91757.
- `ShorPlacedConditions1`, indices 38–75, session 66553.
- `ShorPlacedConditions2`, indices 76–112, session 14904.
Logs are `shor-placed-conditions{0,1,2}-1.log`. Progress files are
`placed-bank{0,1,2}-progress.txt` and corresponding `-leaves.txt`; exact residuals are in
`placed-residuals/`. Count only completed files and their gates; OPEN conditions are not proofs.

The saved artifact, whole-program coverage and fresh-main-source validation status are
unchanged from section 71. Continue toward actual saved Shor closure, not a helper-only stop.

## 73. General placement construction checked; placed admission is being assembled

`ShorPlacedLoopGeneral.lean` attempt 4 passes `buildsAt` for arbitrary off/site/record and
record map, with the real hygiene hypotheses; exit zero, peak 2,567,897,088 bytes. It applies
`deriveLoop_isSome` with explicit initial scope/cursor and reuses the child-width proof.
Do not retry the two stopped reductions or attempt 3's ambiguous implicit entries.

`ShorPlacedLoopCertificate.lean` passes all three gates (`certificateAt`, `located`, and
`conditions_view`), exit zero, peak 5,511,901,184 bytes. The canonical `located` certificate
uses symbolic offset/site/record variables and retains the caller's arbitrary record map.
Its conditions are proved equal to the explicit loop condition view, not assumed.

`ShorPlacedBodyBoundaries.lean` passes three gates (`body_lower`, `body_upper`, `bounds_exact`),
exit zero, peak 2,587,934,720 bytes. The scalar dispatcher proves the resource interval
`[R + record + (2868*bits+189)*w, R + record + (2868*bits+189)*(w+1))` and the existing callee
bounds prove zero compiler error/unit amplification.

`ShorPlacedConditions0` now passes all 38 gates (indices 0–37), whole-file exit zero, no OPEN
conditions, peak 4,457,345,024 bytes. Banks 1/2 remain running in sessions 66553/14904.
No nonempty placed residual file had been produced at this checkpoint; that is progress,
not acceptance of unfinished banks.

Prepared, not yet checked: `ShorPlacedBodyAdmission.lean` explicitly supplies all 113 proofs;
`ShorPlacedLoopAdmission.lean` applies the body proof and boundaries under global capacities.
`finish-placed-admission.ps1` (session 61574) waits for both complete banks and the boundary
check, verifies their exit codes and exact gate counts, then checks these two assemblies.
If any bank is incomplete it stops; it cannot silently call missing conditions proved.

`ShorPlacedLoopBounds.lean` is independently checking the exact bound recurrence and interval
of `located` (session 4346, `shor-placed-loop-bounds-1.log`). Verify the final report.

Normalization reminder for final composition: `measNorm` changes `.meas` into a singleton-Z
`.measP`, whose allocator uses the parity ancilla. A blanket all-input channel-equality claim
would be wrong without its clean-ancilla conditions. Reuse `printedMeasure`,
`ContractiveMeasurementPacket.readout` and the existing printed-readout infrastructure.
`normApp` also still needs actual loop/placement transport beyond `runFragment`. Neither the
current raw loop certificate nor these construction gates prove the saved artifact.

No main proof source or saved artifact was changed in this follow-up; only this handoff and
ledger were updated in the main checkout. All new Lean work is in the established scratch
private-lean directory. Fresh source-matched publication/build and whole Shor remain open.

## 74. General placement admitted; printed readout; inverse construction progressing

All 113 general placed-body conditions passed: bank0 38, bank1 38, bank2 37.
The complete body admission, placed-loop physical admission, and retained-call physical
admission also passed. The last module has three gates including zero compiler error.
These entries are symbolic `offset`/`site`/`record` with arbitrary incoming CMap. They are
not a theorem about every arbitrary GExpr entry, inverse argument, or enclosing MCP.
Evidence: SCRATCH/placed-and-inverse-checkpoint-20260918.json records full exit codes,
exact gate counts and worker peaks. The largest placed bank peak was 5,439,156,224 bytes.

ShorPrintedReadout.lean was published in the main audit directory, byte-identical to the
accepted scratch module. It checks the normalized raw library, resolves that library,
uses the printed single-Z measurement packet, and proves measurePhase admission with
unit bounds. All eight gates passed in shor-printed-readout-4.log, exit 0, peak
3,124,109,312 bytes. Its context pins BOTH compilerGs and pgs to the printed library.
This is the printed readout callee, not normalization transport for all Shor. The saved
.qppm is unchanged; final aggregate/source matching is still required.

Inverse modular addition now constructs at its actual inverse argument. The named-entry
probe passed; counting and actual loop-body entries also passed with arbitrary CMap.
The raw empty-cache probes failed at both small and larger fuel; the existing audit already
identifies descending loops as a required cache case. Rebuilt current comparison/masked/
constant caches avoid importing the obsolete ConcreteProven duplicate namespace.

Inverse loop layout now passes six gates in shor-inverse-loop-layout-2.log, exit 0,
peak 6,510,546,944 bytes. Attempt1 exceeded Lean memory while comparing two entire generated
certificate widths. Attempt2 uses a small width_from_scope lemma and independently scoped
syntax; it reuses each certificate's existing scope_eq rather than expanding both certificates.
Do not count gates printed by attempt1 as accepted-file evidence.

A small generic descending certificate producer was added in SCRATCH:
CertifiedBackwardLocal.lean (five gates) and CertifiedBackwardLoop.lean (four gates).
It retains the stronger backward packet required for reverse iteration, then forgets only
that extra preservation evidence. It infers the actual layout, checks widths/hygiene, and
uses the existing loop theorem. ShorShiftedDescending.lean passed its two gates on the
actual localControl/localScratch arguments, shifted data offset, and arbitrary CMap.
These files remain scratch-only; physical admission for that test is still pending.

Active work at this checkpoint: ShorInverseLoopCertificate (session 98579) and
ShorInverseDirectCapture (session 57717). The old raw inverse iff capture exceeded the
8 GiB watchdog (observed 9,238,503,424 bytes, stopped, exit -1); no proof was accepted.
The direct capture avoids simultaneously expanding a second complete condition tree.
The raw conditions_same equality probe failed and must not be imported.

Remaining: inverse and shifted enclosing-callee physical admission/assembly, full Shor
composition, normalization for the remaining saved program/library, actual approximate
.qppm proof, and a fresh source-matched aggregate. Whole-Shor remains OPEN; coverage 8/10.

## 75. Direct inverse route reuses the admitted modular body (2026-09-18)

The automatic inverse capture route is superseded by direct certified composition.
Only the masked-preparation values in conditional addition and controlled comparison change.
Existing comparison/subtraction/copy certificates are reused. All declarations below are
still in SCRATCH/private-lean; the saved .qppm and whole-program status remain unchanged.

Accepted complete checks (exit 0, all listed gates clean):
- ShorInverseMasked, attempt1: 3 gates; arbitrary-operand masked certificate and condition reuse.
- ShorInverseCondAdd, attempt2: 6 gates; actual !ctl!condAdd with inverse value.
- ShorInverseCtrlCompare, attempt1: 9 gates; actual !ctl!ctrlCompare with inverse value.
- ShorInverseModularDirect, attempt1: 5 gates; actual !ctl!cAddModN, fuels31/142,
  arbitrary entries/CMap, conditions equal to the old calledCertificate for EVERY environment.
- ShorInverseModularMetadata, attempt3: 4 gates; exits, width, lower/upper boundaries equal.
- ShorInverseStageBounds, attempt3: 6 gates; both changed stages have exact bounds.
- ShorInverseModularBounds, attempt2: 4 gates; complete inverse modular call exact bounds.
- ShorInverseDirectLoop, attempt4: 3 gates; certified inverse multiplication loop, peak
  2,678,202,368 bytes. Reuses old loop count metadata through proved equalities.
- ShorInverseDirectConditions, attempt1: 2 gates; named-entry inverse loop conditions equal
  to the admitted placed original loop, all environments, peak6,629,498,880 bytes.
- ShorInverseDirectCall, attempt1: 4 gates; source/target pins and actual retained inverse
  !ctl!modMulConst call at arbitrary expression entries with loop hygiene.
- ShorInverseEnvironment, attempt1: 1 gate; adding arbitrary ainv to the numeric environment
  preserves old physical conditions, peak6,982,635,520 bytes.
- ShorInverseDirectBounds, attempt1: 3 gates; inverse loop exact bounds, peak5,520,228,352 bytes.

Traps: bounds are not definitionally equal when a guard uses a different value; use the
existing generic preparation exact-bound theorem, then compose exact bounds. Metadata
attempts1/2 failed for precisely that equality. StageBounds attempt2 was a malformed
PowerShell string-array edit; attempt3 fixes it. ModularBounds attempt1 had a redundant
post-apply tactic (no goals); only attempt2 counts. Loop attempts1-3 failed elaboration;
when applying deriveLoop_isSome, defer the certificate argument with a hole until count
metadata is elaborated, then supply the actual certificate. Do not unfold two complete
certificates merely to align their metadata.

At this checkpoint ShorInverseDirectAdmission is running, attempt1, session9447.
It includes arbitrary ainv and all existing physical capacities, and zero compiler error.
ShorInPlaceSwapProbe attempt1/session12533 checks actual swap construction AFTER the original
multiplier's output positions/map. Neither running check is accepted evidence yet.
Remaining: enclosing in-place/shifted MCP admission, full-program composition, normalization
for the saved remaining library/program, actual approximate .qppm proof, fresh source-matched
publication/build. Whole Shor OPEN, ledger whole-program coverage still8/10.

## 76. Inverse retained call physically admitted; composition metadata bottleneck

ShorInverseDirectAdmission attempt6 passes ALL three gates, exit0, peak5,671,636,992 bytes:
locatedCall, physical_call_admission, call_error_zero. This is the actual inverse
!ctl!modMulConst call, named offset/site/record entries, arbitrary CMap and arbitrary ainv.
Its physical assumptions are the same capacity/separation inequalities as the original call.
All 113 old body conditions are reused through proved condition equality; no algorithm proof
was repeated. Keep calledAt, both original/inverse located, and certificateAt locally
irreducible while applying interface theorems. Explicitly unfold located at a bound theorem
when crossing to certificateAt. Attempts1/3/4/5 were stopped for unproductive expansion;
attempt2 failed two change steps through a locally irreducible located. No earlier attempt
counts. Attempt6 includes harmless scratch stage diagnostics, to remove before publication.

ShorInPlaceSwapProbe attempt1 passes2 gates, exit0, peak5,843,488,768 bytes. The actual swap
build uses the original multiplier's OUTPUT scope and record map, not zero entries.
ShorInPlaceSequence attempts1/2/3 and ShorInPlaceSwapAdmission attempt1 were manually stopped;
no sequence or swap physical admission was accepted. Sequence3 reached the swap definition
and spent its remaining time expanding metadata to establish the inverse caller hygiene.
The direct recursive shifted-in-place experiment ShorShiftedInPlaceProbe attempt1 FAILED
Lean's8000MB limit (peak8,388,669,440 bytes); no valid builds theorem. Do not retry that full
expansion unchanged.

A narrow compositional fix is now checked:
- CertifiedLoopMetadata attempt2,1 gate, exit0: deriveLoop_metadata proves the exact output
  scope and record cursor from existing count/child certificates, without reducing their bodies.
- ShorPlacedLoopExits attempt1,1 gate, exit0, peak2,546,417,664: specializes this to the existing
  original multiplier loop at arbitrary expression entries.
- CertifiedExplicitExits attempt1,2 gates: withExits exposes these PROVED exact metadata fields
  while preserving the original conditions and all semantic/allocation proofs. Check its report
  for final exit before importing (both gates printed at this checkpoint).

Active next module ShorInPlaceCompactFirst attempt1/session98035 uses these equalities to
expose compact first-stage metadata. Next rebuild the swapped stage from compactFirst, expose
its small loop output interface, and compose the inverse stage through that interface.
Do not fall back to repeatedly expanding large Option.get certificate terms for metadata.

The saved .qppm remains unchanged and whole Shor remains OPEN. No final full-program claim.
Evidence index SCRATCH/direct-inverse-checkpoint-20260918.json records accepted checks through
inverse bounds and the swap construction; the admitted inverse call and metadata helpers
above are newer than that index and have their individual complete logs/reports.

## 77. Actual in-place sequence and two stage admissions checked in scratch

The actual multiply(a), swapAccMult, multiply((N-ainv)%N) sequence is constructed and
wrapped as the retained !ctl!modMulInPlace call: ShorInPlaceCompactSequence attempt3
(2 gates, exit0, peak3,384,926,208), ShorInPlaceDirectCall attempt1 (2 gates, exit0).
These are certificates with generated conditions, NOT whole-call physical admission.

The middle swap now IS physically admitted at the first multiplier's actual output:
ShorInPlaceCompactSwapAdmission attempt3 (1 gate, exit0, peak4,617,150,464). Use
qppm_prepare_closed followed by ring_nf at * and omega. qppm_discharge_conditions timed
out; qppm_solve_closed reached arithmetic but lacked polynomial normalization.
The first multiplier's conditions under the enclosing ainv environment are admitted by
ShorInPlaceFirstAdmission attempt4 (1 gate, exit0, peak5,429,157,888). Its result concerns
first.packet.conditions; compactFirst only changes proved output metadata.

ShorInPlaceBoundaries attempt1 proves BOTH record joins (4 gates, exit0,
peak5,701,246,976). ShorInPlaceAdmissionRule attempt2 (2 gates, exit0, peak7,123,730,432)
combines three admitted stages into the actual retained call. The only missing premise
for this named-argument in-place route is the inverse stage at the post-swap positions.

Placement facts: ShorInPlaceSwapScopeFacts attempt3 (6 gates), ShorAccSwapRecords attempt2
(1 gate), ShorInPlaceExplicitLast attempt3 (3 gates) pass. ExplicitLast exposes the post-swap
cursor and proves condition equality to compactLast. New generic CertifiedCallIntervals
and CertifiedLoopIntervals, and their original/inverse specializations, avoid reducing
large generated certificates to read their intervals. ShorInPlaceSwapIntervals attempt2
passes both endpoints; attempt1's upper endpoint was NOT definitionally equal because
of association/order of natural additions and products. It requires arithmetic, not rfl.

IMPORTANT performance traps: raw rw over generated packet projections repeatedly expands
large terms. congrArg of an explicitly typed function of the cursor closes the same proof
quickly. Keep calledAt/certificateAt/large packet definitions and sitePitch/recordStep
locally irreducible when applying their interface theorems. Explicitly provide sf, src,
context and entry parameters to generic certificate metadata theorems. Interface-only
checks should initially use 200000 heartbeats, exposing errors within a minute rather
than spending many minutes in an unchanged whnf. Do not count ACCEPTS after a file error.

Inverse placement capture: ShorInPlaceLastCapture attempt1 passes its conditional assembly
(1 gate, exit0, peak7,502,675,968); it captures 3 obligations, NOT admission. The third
expands into353 leaves. ShorInPlaceLastConditions attempt1 was stopped after only a few
leaves, peak8,360,919,040, with retained unsolved goals. Nothing from that file is accepted.
ShorInPlaceLastLeaves attempt1 now splits that third obligation for bounded independent
checks. ShorInPlaceError attempt1 is also running. Do not count either until full exit0.

Capacity formulas for all three stages: D+site+(1912*bits+187)*bits <= R and
R+record+(5736*bits+561)*bits <= M. Existing wire separation and dim bounds still apply.
The inverse starts at site+(956*bits+63)*bits+61*bits and
record+(2868*bits+189)*bits+183*bits. These are derivations from the actual constructors.

Evidence index: SCRATCH/in-place-checkpoint-20260918.json records17 accepted modules,
34 gates with source hashes and logs. AdmissionRule and later running checks are newer
than that index. All listed additions are scratch-only; no new source-matched aggregate
is claimed. The main .qppm is unchanged. Whole Shor stays OPEN, coverage8/10.
Still required: inverse placement admission, shifted-control MCP instance, whole-program
composition, remaining saved normalization, final approximate .qppm proof, publication
and fresh --target snapshot/aggregate validation. Continue until actual closure; do not
stop at this helper milestone. No sorry/custom axioms/native_decide or dropped source error.

## 78. In-place call physical admission closed (2026-09-18)

Scratch-only: `ShorInPlacePhysicalAdmission.physical_admission` completed with exit 0,
one clean verifier gate, no errors, peak 2,437,394,432 bytes. It proves the actual retained
`!ctl!modMulInPlace` call's complete generated physical conditions at named entries.
The hypothesis includes the data/control/scratch separation conditions, ancilla capacity
`D + site + (1912*bits+187)*bits <= R`, record capacity
`R + record + (5736*bits+561)*bits <= M`, and `M < dim`.
All 101 inverse-body transfer conditions passed (34+34+33 gates, no OPEN/errors), and
`ShorInPlaceInverseBodyAdmission` assembled them with one clean gate, exit 0.
`in-place-physical-checkpoint-20260918.json` in the refactor scratch directory records
source hashes, logs, counts and memory reports. This extends, not replaces, the previous
construction/checkpoint evidence. `ShorInPlaceError` separately proves zero compiler error
for this arithmetic call; it does not remove the source or QFT approximation budget.

The failed raw last-loop capture route is superseded by `ShorInPlaceInverseBodyCapture`,
three inverse condition banks, the body bridge/intervals, and `ShorInPlaceLastFromBody`.
Do not count `ShorInPlaceLastOuterConditions`: one leaf remained OPEN despite exit 0.

Whole Shor remains OPEN; 8/10 ledger coverage is unchanged. Still needed: shifted MCP
argument/offset instance, enclosing composition, printed normalization and actual approximate
QParamSpecPPM theorem in the saved `.qppm`, then fresh aggregate/source-match validation.
No main artifact changes and no commits. A shifted modular capture is being checked using
the already accepted shifted frontend construction and the existing original admission at
evaluated control/scratch/offset; do not count that capture as an admission theorem.

## 79. Actual shifted descending calls closed; compact modular construction (2026-09-18)

Scratch-only. `ShorShiftedDescendingClosed` completed exit 0, four clean gates, no errors,
peak 3,189,395,456 bytes. Its `physical_admission` covers both actual retained calls
`!ctl!umaChainRev` and `!ctl!majChainInv` at args `[bits,2,3*bits+3,3*bits+4]`, arbitrary
entry offset/site/record GExprs, arbitrary environment and CMap. Entries must be free of the
local `k` binder. Bounds are `off.eval + 3*bits.eval + 5 <= D`,
`D + site.eval + 103*bits.eval <= R`, `R + record.eval + 309*bits.eval <= M`, `M < dim`.
Thus shifted placement `off = offset + bits` is supported without another placement proof.
Source and target body pins explicitly handle target binder hygiene; no new call semantics.

Supporting checked modules (all exit 0/no errors):
- `CertifiedBackwardConditions` and `CertifiedBackwardSuccess`: one gate each.
- `ShorShiftedCarry` attempt 3: two gates; direct generic-entry local/call construction.
- `ShorShiftedCarryAdmission` attempt 1: one gate; physical leaf theorem for all three variants.
- `ShorShiftedCarryIntervals` attempt 1: two gates; record interval [R+record,R+record+309].
- `ShorShiftedCarryLoop` attempt 2: two gates; generic-entry descending construction.
- `ShorShiftedCarryLoopConditions` attempt 1: two gates; condition view and record stride309.
- `ShorShiftedCarryLoopAdmission` attempt 3: one gate; full physical loop admission.
- `ShorShiftedCarryCache` attempt 1: two gates; typed loop reuse by the production frontend.
- `ShorShiftedModularCompact` attempt 1: two gates, peak6,583,246,848 bytes. Same actual
  shifted modular-addition construction as the previous probe, now reusing typed descending
  certificates. Construction ONLY: no modular physical-admission theorem yet.

The ten-module index before the final descending wrapper is
`shifted-carry-checkpoint-20260918.json` (16 gates, source hashes and memory reports).
The wrapper's separate full log is `shor-shifted-descending-closed-1.log`.

Failed approaches, not results:
- `ShorShiftedModularCapture` attempt1 timed out at the iff expression's elaboration;
  attempt2 used local opacity but was stopped at8,637,808,640 bytes.
- `ShorShiftedCarry` attempt1 used the automatic builder at arbitrary GExprs: its decidable
  syntax-equality branches do not reduce for arbitrary expression variables. Direct compiler
  constructors fixed it. Attempt2 omitted `out := ...` on `Summary.local`, leaving metavariables.
- LoopAdmission attempt1 had a simplified `True` field and a let-bound environment rewrite;
  attempt2 used an unavailable Ex5 helper. Attempt3 uses the imported EmbedMap theorem.

A new `ShorShiftedModularCompactCapture` is running against the compact construction;
count no claim until exit0, residual banks and final assembly all pass. Prepared banks
`ShorShiftedModularConditions0/1/2` still import the OLD failed capture and must be redirected
if this new capture succeeds. These banks have not been run. The compact cache has one
121-character line to wrap/recheck before publication. All new proof work remains scratch;
whole-Shor saved `.qppm` obligation remains OPEN, ledger coverage remains8/10.

## 80. All three shifted carry calls admitted; compact transfer still pending (2026-09-18)

`ShorShiftedMajorityClosed` attempt1 passed exit0, four clean gates, peak3,079,860,224 bytes.
Together with section79's two descending calls this covers all three actual shifted carry-chain
calls at arbitrary offset/site/record expressions. The ascending loop reuses the same proved
carry-cell admission and the compiler's existing `forRangeH` rule. Its conditions and physical
admission are in `ShorShiftedForwardConditions`1 (two gates) and
`ShorShiftedForwardAdmission`2 (one gate), all complete/no errors. Construction is
`ShorShiftedForwardCarry`1 (two gates); `CertifiedRightLoopRules`1 supplies the success and
condition projection rules (two gates). `ShorShiftedMajorityCache`1 adds ascending typed reuse
(two gates). `ShorShiftedModularAllCarry`1 then builds the actual shifted modular call using
both typed carry routes: exit0, two gates, peak4,843,356,160 bytes. Still construction only.
The evidence/hash index is `shifted-all-carry-checkpoint-20260918.json` (19 clean gates plus
one metaprogram module without verifier exports, all exit0/no errors).

`ShorShiftedModularCompactCapture`1 was deliberately stopped after670 CPU seconds near the
memory cap (peak8,381,222,912 bytes), no acceptance. Do not restart it unchanged.
`ShorCachedSplit`2 is a checked metaprogram that memoizes repeated record projections before
splitting a condition iff; generated proof terms still go through the kernel. Attempt1 only
failed to print a Kernel.Exception diagnostic; attempt2 compiles and its smoke proof passes.
`ShorShiftedModularCachedCapture`1 is now running on `ShorShiftedModularAllCarry` with this
splitter. As of this entry it has no result; do not claim an admission. The three prepared
`ShorShiftedModularConditions0/1/2` banks now import THIS new cached capture, iterate indices
modulo3 dynamically, and write unsolved residuals to `shifted-modular-residuals`. They have
not yet been run. Check a successful capture's residual count before executing them.

All new modules remain scratch-only. No main carry proof files have yet been copied; a possible
publication closure comprises five generic backward/right-loop files plus eleven shifted-carry
proof files. Checked no target paths existed yet. Main `.qppm` and coverage8/10 unchanged.
Continue through modular addition, shifted multipliers/MCP, printed normalization and the actual
approximate target spec. Neither accepted carry calls nor the named-entry in-place theorem
constitute whole-Shor correctness.

## 81. Carry closure copied to main; fresh aggregate pending (2026-09-18)

Sixteen checked carry proof/dependency modules have now been copied to their repository
namespaces, plus `ShorShiftedCarryContracts.lean` importing both actual-call contracts.
Private import names were rewritten to their corresponding repository module names. One long
line in `CertifiedBackwardLocal` was wrapped; no proof statements were changed. The source
backup bundle is `shifted-carry-publication-sources-20260918`; the path/hash mapping is
`shifted-carry-publication-20260918.json`. All main copied lines are under100 characters,
and a scoped scan found no sorry/native_decide/axiom declarations or unresolved private imports.
The fresh snapshot and aggregate build are PENDING: do not resnapshot the warm workspace
while `ShorShiftedModularCachedCapture` is running. After the active checks end, snapshot with
`--target FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryContracts`,
build that aggregate, and verify the source manifest. No saved `.qppm` changes and no commits.
The ledger now records the in-place and shifted-carry scope, with aggregate validation pending.

The cached whole modular capture is still running without an acceptance; memory remains
below the per-process cap. A smaller composition route is being prepared in parallel:
`CertifiedRightLoopMetadata`1 passed one clean gate, peak2,205,196,288 bytes;
`ShorShiftedForwardExits`1 is being checked (loop and actual majority-call output metadata).
`ShorShiftedAdder` is written but not checked: it uses these exits to compose the already
proved actual majority and unmajority calls at the real returned entries. It imports
`CertifiedExplicitExits`. This can replace another large recursive frontend expansion.
Do not count either pending file as accepted. Continue toward whole Shor; coverage8/10 unchanged.

## 82. Published shifted-carry closure validated (2026-09-18)

The cached whole modular capture in section80 was stopped without acceptance after809 CPU
seconds (peak7,352,811,520 bytes). Do not run the prepared modular condition banks: their
capture has never succeeded. Aggregate carry attempt1 was also stopped, while rebuilding
ShorCondSubSuffix through an unnecessarily broad syntax import; it is not an accepted build.

The three new carry files now use local, identical wire expressions and minimal existing
carry imports. Their actual source/target pins still pass. Backups and prior publication index:
`carry-import-pruning-backup` in the current scratch. No legacy arithmetic proofs were edited.
Fresh --target snapshot:3705 inputs,3511 modules,307 stamped readers,no unresolved paths.
`shor-shifted-carry-contracts-2.log` PASSES:4313 jobs,exit0,no stopped workers;
maximum worker peak3,314,675,712 bytes. `validate-shifted-carry.py` reports success:true,
36 new clean exports,895 target inputs,no missing/rejected exports or target/source mismatch.
Full report: `shifted-carry-source-validation/ShorShiftedCarryContracts.validation.json`.

Scratch continuation imports now refer to the published main carry modules, avoiding duplicate
short-module declarations. `CertifiedRightLoopMetadata-main-imports-1` passes one gate;
`CertifiedRightLoopIntervals-main-imports-1` and `CertifiedBackwardIntervals-main-imports-1`
each pass one gate. `ShorShiftedForwardIntervals`1 passes one gate. DownIntervals1 failed
because the generic child certificate could no longer be inferred from an interval conclusion;
attempt2 supplies it explicitly and is pending. ForwardExits3 is pending; attempt2 only failed
because a concurrent old aggregate temporarily removed ShorCondSubSuffix.olean. Avoid checking
against dependencies currently being rebuilt. ShorShiftedAdder, CalledIntervals and
AdderAdmission are written but not checked. Do not count them. Whole Shor remains OPEN,8/10;
no `.qppm` change and no commit. Continue arithmetic composition, printed normalization and
actual approximate target theorem, without expanding the whole modular proof again.

## 83. Actual shifted adder physically admitted (2026-09-18)

Scratch `ShorShiftedAdder`1 PASSES five clean gates,peak2,943,102,976 bytes. It composes
actual retained majority and unmajority calls at their exact returned scope/record positions,
then pins the actual !ctl!adder body. `ShorShiftedAdderAdmission`2 PASSES four clean gates,
peak3,306,745,856 bytes. Its physical theorem uses arbitrary env/cmap/off/site/record expressions,
all k-free, with off.eval+3*bits.eval+5≤D, D+site.eval+206*bits.eval≤R,
R+record.eval+618*bits.eval≤M, M<dim. No assumed target semantics or algorithm reproof.
The nine-module hash/log index is `shifted-adder-checkpoint-20260918.json` (18 clean gates).
This result remains scratch-only pending a larger arithmetic publication checkpoint.

Supporting: ForwardExits4 passes2 gates (3 omitted a final scope rfl); DownIntervals2 passes1
(explicit child certificate fixed inference); ForwardIntervals1 passes1; CalledIntervals1
passes2. AdderAdmission1 failed solely because qppm_kernel_rfl was applied to membership
negation. Attempt2 proves a free-variable-list equality first, then simp; full file passes.

`ShorShiftedMasked`1 could not start because ShorCondSubSuffix.olean was removed by the stopped
old build. The existing masked framework transitively imports it. Fresh snapshot for
ShorMaskedInstanceSummaries:3766 inputs,3572 modules,307 readers,0 unresolved. Existing
dependency rebuild `shor-masked-dependency-restore-1.log` is running; wait before retrying
masked checks. `ShorShiftedMaskedAdmission` is drafted, untested. CertifiedBackwardMetadata1
is running independently against stable carry dependencies to expose adder final exits.
No resnapshot while these readers run. Whole Shor still OPEN; saved .qppm unchanged.

## 84. Shifted adder output and zero-error contract complete (2026-09-18)

`ShorShiftedAdderOutputs`2 passes2 gates; `ShorShiftedAdderScalars`1 passes4 gates, including
final scope/site206*bits, final records618*bits and freshness for any binder unequal to bits.
`ShorShiftedAdderExact`2 passes4 gates, including the actual called packet's error_zero.
This completes the local shifted-adder contract, in scratch. It does NOT close Shor or erase
source approximation. New accepted checks are indexed in
`shifted-adder-complete-local-checkpoint-20260918.json` (20 gates,including masked construction).
Earlier 18 gates are in section83's index; these are separate source/log hashes.

Important correction for future proofs: qppm_kernel_rfl cannot reduce a symbolic loopBuild's
isExact through its unknown hygiene decision. The first AdderOutputs attempt failed at that
exactness proof; output/interval proofs themselves were valid. The fix is generic loop-result
projection theorems, proved by splitting the builder with its success/hygiene witnesses:
CertifiedRightLoopExact1, CertifiedBackwardExact1, CertifiedCallExact1 each1 gate;
ShorShiftedCarryExact1 two gates; then the actual call/adder exactness composition. All pass.
AdderExact1 also needed parentheses around Boolean conjunction before '= true'.
CertifiedBackwardMetadata1 passes1; DownExits2 passes2 (attempt1 needed explicit Scope type).

Existing dependency restoration now PASSES: ShorMaskedInstanceSummaries aggregate4373 jobs,
exit0,no stopped workers. The formerly missing ShorCondSubSuffix rebuilt in905s and passed
both gates. Source report `masked-source-validation/dependency-restoration.validation.json`
success:true,955 target inputs,no mismatches or unresolved paths. No old proof source edited.
`ShorShiftedMasked`2 passes2 gates,peak2,494,435,328 bytes, with generic value and live entries.
MaskedAdmission1 failed five residual conditions: source-capture plus unexposed site arithmetic.
MaskedAdmission2 is running; it supplies source_capture and an inside-evaluation equation before
closed splitting. Do not count it until full success. No other own checks are running.
Continue masked/conditional/modular addition, shifted multiplication/MCP, saved normalization,
and the actual approximate .qppm obligation. No artifact change; whole Shor still OPEN,8/10.


## 85. Compact branch/loop admission and shifted conditional addition (2026-09-18)

Whole Shor remains OPEN,8/10; no saved .qppm change. All results below are scratch-local.
MaskedOutputs1 passes3 gates; MaskedScalars1 passes6. CondAdd2 passes7 gates for the
actual !ctl!condAdd composition at arbitrary value/live entries; CondAddOutputs1 passes5
(exits,248*bits sites,744*bits records,isExact,error_zero); CondAddScalars1 passes3.
These zero-error facts concern the compiler packet, not the approximate input spec.

MaskedAdmission2 and5 were stopped after404/279 CPU seconds; no accepted result.
Attempts3/4 failed on scalar shapes; broad qppm_prepare_closed expands skip cursor spines.
Replaced that approach with generic masked branch and loop facts:
ShorMaskedLoopConditions1 PASSES1 gate (exact iff for generated loop conditions).
ShorMaskedBranchAdmission2 PASSES4 gates,peak2,595,598,336 bytes: skip conditions,
run-next21,run-record63,branch conditions. BranchAdmission1 failed only the interval join:
run.hi=skip.lo is not definitional. The proof now uses preparation_count/run_record_eval.
MaskedAdmission6 failed only scalar simplification; attempt7 is checking. CondAddAdmission
is written but not checked yet and depends on masked admission. Constant branch/loop
analogues are newly drafted; ConstantBranchAdmission1 checking. Do not count running checks.


Section85 update: MaskedAdmission7 PASSES1 gate,peak2,576,060,416 bytes. Compact loop/branch
composition eliminated the long cursor-spine expansion. CondAddAdmission2 PASSES1 gate,
peak3,054,694,400 bytes: physical end bounds248*bits ancillas,744*bits records, generic value,
live entries and map. Attempt1 failed avoidsCheck on the symbolic value. The correct proof
pins gadget.body.loopBinders=[] and simplifies avoidsCheck; no value freshness was needed
at this call boundary (nested prep still uses its explicit freshness proof).
Accepted42 gates/source+log hashes are indexed in
`evidence/shifted-conditional-addition-checkpoint-20260918.json` in the scratch workspace.

ConstantBranchAdmission1 passes4; ConstantLoopConditions1 passes1; ShiftedConstant1 passes2;
ShiftedConstantAdmission1 passes1; Outputs1 passes3; Scalars1 passes6. Generic value/live
entries with3*bits ancillas and9*bits records. Last6 gates are outside the42-gate index.
ShiftedCarryExitScalars1 passes8 for both forward/backward cursor scalars and freshness.
ShiftedCompareCopy2 passes2 (actual shifted CCX,21 ancillas,63 records); attempt1 used the
reserved word scoped as a definition name and failed. CopyOutputs1 checking; CompareEntries
written but untested. Comparison/modular multiplication/MCP/whole Shor remain open.


## 86. Shifted comparison construction matches actual call (2026-09-18)

Scratch ShorShiftedCompare2 PASSES7 gates,peak3,232,231,424 bytes. Five stages consume actual
preceding allocation exits; the copy's map is retained into inverse carry and final prep.
Parent !ctl!compareConst certificate sf31/tf140 uses arbitrary value/offset/site/record/cmap.
Trap caught by the source and target pins: comparison prepares 2^bits-value, not value.
Attempt1's component composition checked but both call-body pins FAILED. Attempt2 corrects
first/fifth prep inputs to complement value with its proved binder freshness; no semantic
assumption or weakened statement was introduced. Admissions and Outputs attempt1 now running.
Physical target bounds212*bits+21 ancillas,636*bits+63 records; not counted until checked.

CompareCopyOutputs2 PASSES8 gates. Attempt1 failed missing site-hygiene import and using
kernel_rfl on free-variable concatenation. Fix proves base=advance63 record, then simp on
freeVars. The complete map stays exact. CompareEntries1 PASSES6 gates (entry freshness,
site4=209*bits+21 and records4=627*bits+63). Additional32 accepted component gates indexed in
`evidence/shifted-comparison-components-checkpoint-20260918.json`; disjoint from section85's42.

ShiftedFlagMasked1 PASSES2; Outputs1 PASSES3; Admission1 PASSES1; Scalars1 PASSES6. This is the
actual mask=1 instance needed for !ctl!condSub, with the same generic masked branch/loop theory.
FlagCondAdd1 now checking. FlagCondAdd Outputs/Scalars/Admission are drafted and untested;
ShiftedSubtract is drafted and untested pending those. ShiftedCtrlCompare Entries/construction
are drafted and untested: same comparison composition but masked prep, total248*bits+21 sites,
744*bits+63 records (entry4=227*bits+21/681*bits+63). No saved artifact edits or whole closure.


Section86 update: CompareAdmission2 PASSES1 gate,peak3,364,638,720 bytes. Attempt1 only failed
two nested sequence joins; exposing grouping projections fixes them without unfolding leaves.
CompareOutputs1 PASSES5 and CompareScalars1 PASSES3. Comparison local contract is complete.
FlagCondAdd2 (line-wrap recheck) PASSES7; Outputs1 PASSES5; Scalars1 PASSES3; Admission2
(line-wrap recheck) PASSES1. Flag-masked addition local contract is complete.
CtrlCompare1 PASSES7; Entries1 PASSES6; Admission1 PASSES1; Outputs1 PASSES5; Scalars1 PASSES3.
Controlled-comparison local contract is complete,248*bits+21 sites,744*bits+63 records.
FinalCopy1 PASSES2; FinalCopyOutputs1 PASSES8. All use actual source/target syntax pins and
preserve exact caller/allocator state. No quantum algorithm reproofs or custom axioms.

Additional56 accepted gates are indexed in
`evidence/shifted-comparison-local-closure-checkpoint-20260918.json`. Later CtrlCompare
Admission/Outputs/Scalars, FinalCopyOutputs and FlagCondAddAdmission2 are not in that index.
Current only running own check: ShorShiftedSubtract1. SubtractOutputs is drafted, untested.
ModularEntries, ModularChildren, ModularComposition, ModularWorkAdmission are drafted,
untested, in namespace ShorShiftedModularComposition. They wait for SubtractOutputs.
Proposed parent sf37/tf146; work sf35/tf144. Work bounds956*bits+63 ancillas,
2868*bits+189 records. Exact child maps are chained, then the parent branch resets its local
record map per the existing semantics; do not assume its final map equals the last copy map.
Whole Shor still OPEN,8/10. Saved .qppm remains unchanged; no whole-program claim.


## 87. Shifted modular child composition checked; allocation opacity is essential (2026-09-18)

ShorShiftedSubtract1 PASSES5 gates; Outputs1 PASSES2. The wrapper reuses FlagCondAdd at
2^bits-value; no arithmetic algorithm reproof. FinalCopyOutputs1 PASSES8; all modular children
are now locally closed. Additional25 gates indexed in
`evidence/shifted-modular-children-local-checkpoint-20260918.json` (disjoint from42/32/56).
ModularEntries1 PASSES10 gates,peak2,566,918,144 bytes, including exact entry4 accounting
956*bits+42 sites /2868*bits+126 records before the last copy.

ModularChildren4 PASSES6 gates,peak2,579,525,632 bytes. It attaches completed callee contracts
at explicit preceding exits and composes work at sf35/tf144. Attempts1/2/3 were manually
stopped after179.64/264.52/308.27 CPU seconds, respectively; exit-1, no accepted full module.
Ground1 PASSES3 gates (condAdd29,compareConst31,condSub30 for arbitrary arguments), proving
source-call resolution was not the semantic gap. Diagnostic FirstProbe1 passed first in
isolation. FullTrace1 located the slowdown at second; stopped69.34CPU. Neither probe is
production coverage. Probe line wrapping changed after its diagnostic check; do not hash it
as a current accepted module. Root Children source now has NO diagnostic #eval commands.

Decisive fix: mark records1..records4 local irreducible in the parent; use explicit child
Certificate result types; expose one record definition only in the exits-equality proof
(simpa only [recordsN] using child.exits.2). Opaquing only the completed called definitions
was insufficient. Do not let parent type checking re-expand the allocation graph. Source
fuel increases now reuse Ground1's checked facts. Child shapes/conditions were unchanged.

Currently checking ModularComposition1 (parent sf37/tf146) and ModularWorkAdmission1.
ModularAdmission, Outputs, Scalars are drafted but untested. Do not count until full checks.
Publication plan `shifted-modular-publication-plan-20260918.json` was a dry-run only (68 files,
no existing targets); it predates the added Ground and Scalars modules and must be regenerated.
No new scratch arithmetic modules published yet. No saved .qppm change. Whole Shor OPEN,8/10.


## 88. Shifted modular-adder local contract closed; aggregate pending (2026-09-18)

ModularComposition1, WorkAdmission1, Admission1, Outputs2, Scalars2 all pass completely.
Together with Entries1/Ground1/Children4: 33 distinct accepted gates, indexed with source
and log hashes in `evidence/shifted-modular-local-closure-checkpoint-20260918.json`.
The actual !ctl!cAddModN certificate uses source fuel37 and target fuel146. Physical
admission, explicit output states, intervals, binder freshness, exactness and zero added
arithmetic error are proved. Sites956*bits+63; records2868*bits+189. Source approximation
is not removed by the local arithmetic error-zero result.

Published70 dependency modules plus ShorShiftedModularContracts into main, rewriting only
short private imports. All destinations were absent; no existing source overwritten.
Manifest: `shifted-modular-publication-manifest-20260918.json` in scratch. Fresh aggregate
snapshot/build/source/export verification PENDING; do not claim repository validation yet.

Outputs1 failed on redundant omega after simp had closed the goal; Outputs2 removed these.
Scalars1 failed because rewrite did not expose a fuel-increased leaf; Scalars2 explicitly
changes to the leaf's hi projection then reuses its interval theorem. Backups retained.

Multiplier entry work: direct ModularWidth1 kernel reduction FAILED (not definitionally
identical), whole module rejected despite bounded_width gate. Do NOT count it. Derive
width through loop correctness instead. CertifiedRightLoopWidth2 and CertifiedBackwardWidth2
pass one gate each; CertifiedCallWidth1 passes one. ShorShiftedCarryWidth1 currently checking.
ShorShiftedCarryCallWidth, AdderWidth, MultiplierLayout drafted but not yet checked. These
width modules are scratch only and excluded from the published contract aggregate.

Whole Shor remains OPEN, ledger8/10. Saved .qppm unchanged. Still needed: shifted multiplier,
in-place/MCP and whole composition, actual printed normalization, final approximation-aware
saved target obligation and fresh final validation.


## 89. Width projection gap closed compositionally (2026-09-18)

Scratch width API is now accepted through the modular adder. Generic forward-H and
backward loop width projections, call width, carry loop/call widths, adder width,
preparation/copy widths, both conditional additions and both comparisons:17 disjoint gates
in `evidence/shifted-width-components-checkpoint-20260918.json`. Subtraction1, ModularWidth2,
CertifiedLoopSizeExact1 and MultiplierSyntax2 add11 disjoint gates in
`evidence/shifted-modular-width-and-multiplier-syntax-checkpoint-20260918.json`.
ModularWidth2 peak4,838,567,936 bytes; all3 guards accepted, exit0. It replaces the failed
attempt1 kernel reduction with call/loop width theorems and congruence of actual width ASTs.
Width ASTs are not replaced by numerically equivalent syntax: preserve their raw add/mul
nesting and recordPitch expressions for compiler layout equality.

MultiplierSyntax2 proves both forward and inverse actual !ctl!modMulConst body pins.
Attempt1's target_pin was WRONG for arbitrary incoming site: targetBody capture avoidance
can rename w. The corrected target_pin requires w absent from site.freeVars, discharged
by the existing loop-layout hygiene in the intended caller. It rewrites actual gadget
shape/parameters and uses substEWithAvoid/underBinder; no assumed target convention.
This is a scratch prototype correction, not a weakening of the final Shor obligation.

MultiplierLayout1 failed due missing [] syntax on qppm_prepare_closed, not resource totals.
MultiplierLayout2 checking; Loop, Fresh, Conditions drafted but not checked. The count
summary in Loop uses explicit finalScope and recordWidth linked by proven projections,
preventing type checking from unfolding the entire modular callee.

Main aggregate ShorShiftedModularContracts build1 is RUNNING after a fresh target snapshot
(3903 manifest files,3700 modules,313 stamped readers,no unresolved paths). Evidence dir:
`shifted-modular-source-validation`; build session85800. Do not resnapshot while it runs.
After exit0 run scratch `validate-shifted-modular.py` for source and all70-module guard checks.
Whole Shor OPEN,8/10; saved artifact unchanged. No commits or deletions.


MultiplierLayout2 PASSES4 gates, peak3,743,907,840 bytes. MultiplierLoop1/Fresh1 and
Loop2/Fresh2 did NOT check proofs: loader failed on shared warm .olean files that Lake was
rebuilding (MaskedInstanceScalars, then ConstantInstanceRun). A source dependency existence
scan is insufficient while the aggregate runs: later jobs can remove other cached outputs.
WAIT FOR THE WHOLE AGGREGATE TO FINISH before retrying these scratch checks. No source
changes were made between those loader failures. Conditions and Admission are drafted,
unvalidated. Main aggregate still running; whole Shor remains open.


## 90. Repository modular-adder milestone validated (2026-09-18)

`ShorShiftedModularContracts` aggregate1 PASSES,4484 jobs,exit0,no stopped workers.
Peak worker3,677,220,864 bytes. `validate-shifted-modular.py` PASSES:233 expected exports
from70 published dependency modules,none missing/rejected;1066 target inputs match the
snapshot.3903 total manifest inputs; sole mismatch is unrelated main FormalRV.lean,
outside this target's dependency closure and preserved. Evidence:
`shifted-modular-source-validation/ShorShiftedModularContracts.validation.json`.
Published aggregate: `FormalRV/Audit/CompilationApproximation_2026_09_05/
ShorShiftedModularContracts.lean`. This closes the local shifted modular-adder contract,
not whole Shor. Whole-program ledger remains8/10; saved .qppm unchanged.

Stable warm cache now restored. MultiplierLoop3 and MultiplierFresh3 restarted after
aggregate exit0. Their attempts1/2 were loader failures only, not proof checks.
MultiplierLayout2 and MultiplierSyntax2 accepted; Conditions, Admission, Call drafted,
unvalidated. Width helpers remain scratch, not included in this published milestone.


## 91. Shifted in-place multiplication local closure (2026-09-18)

The actual shifted `!ctl!modMulConst` forward/inverse call contract is locally checked:
32 clean guards across11 modules in
`evidence/shifted-multiplier-local-closure-checkpoint-20260918.json`.
The shifted accumulator swap and actual `!ctl!modMulInPlace` call are locally checked:
63 clean guards across18 modules in
`evidence/shifted-swap-and-inplace-local-closure-checkpoint-20260918.json`.
They include every physical admission condition, symbolic allocation exits and intervals,
freshness, and zero ADDED arithmetic compilation error. Incoming source error is not removed.
The in-place call uses source fuel42/target151; sites=(1912*bits+187)*bits;
records=(5736*bits+561)*bits; data requirement off+3*bits+5<=D.

Published49 new modules plus ShorShiftedInPlaceContracts (only new destinations; existing
70-module closure byte-equivalent after import rewrite). Generic ordinary-loop success
was mapped from scratch ShorLoopDerivationSuccess to QParamSpecPPM.CertifiedLoopSuccess.
Publication manifest: shifted-inplace-publication-manifest-20260918.json.
Fresh target snapshot3964 inputs,3759 modules,315 stamped readers,no unresolved paths.
Aggregate shor-shifted-inplace-contracts-1 is RUNNING; do not run scratch checks or
resnapshot until it completes. Then run validate-shifted-inplace.py. Local guards alone
are not aggregate validation. Whole Shor OPEN,ledger8/10,saved .qppm unchanged.

Failed attempts retained: SwapLoop1 supplied getD footprint equality instead of the required
some equality; fixed Loop2. SwapCallOutputs1 omitted metadata/exactness/interval imports;
fixed Outputs2. InPlaceChildren1 made child wrappers irreducible before composition,
blocking definitionally explicit exits; fixed Children2 while keeping called certificates
and intermediate record expressions opaque. No failed attempt counts as accepted evidence.

Next: MCP encode/copy/embed/in-place/copy/encode assembly, top-level composition, saved-target
rail normalization, then the actual approximate .qppm obligation. No commits or deletions.


## 92. Next checks prepared while aggregate runs (2026-09-18; DRAFTS ONLY)

The ShorShiftedInPlaceContracts aggregate remains active in session62047; log
`evidence/shor-shifted-inplace-contracts-1.log`. It is making progress, no errors so far.
Do not resnapshot, edit a compiling module, or run warm-dependent scratch checkers until
exit. After exit0 run `validate-shifted-inplace.py`; expected127 new guards across49
published modules. This is NOT yet aggregate validation.

The named shifted in-place call is locally closed, but the top-level program passes
`ShorStatements.tripConst` expressions as a/ainv. Newly drafted ShorActualMultiplier*
wrappers reuse the existing generic ShorShiftedMultiplierLoop; they accept an arbitrary
multiplier expression fresh for b/w. ShorActualInPlaceArguments.Actuals carries the two
expressions and those freshness facts; tripActuals supplies the actual outer-loop arguments.
Actual in-place composition reuses the already-proved swap and explicit allocation exits.
These drafts import the PUBLISHED main modules (not the old short-import scratch copies).
They have NOT been Lean-checked. No theorem from these drafts counts as evidence.

`next-shor-check-queue-20260918.json` lists22 pending modules in dependency order. Also
check ShorActualInPlaceWidth (draft:3 guards) after ActualInPlaceCall, and the diagnostic
ShorMCPShapeProbe separately (not publishable, contains #eval). The latter prints the raw
MCP target grouping, which must be observed before selecting an assembly constructor.

ShorMCPEncode* drafts cover the actual encodeAdapter reversal: qubitSwap args use
r and bits+(2+(2*bits+1)+0)+(bits-1-r), outer control4*bits+5/scratch4*bits+6.
The explicit +0 was retained from50_Shor.prog line516. Expected leaf61sites/183records
await their own checks; loop binder r; unified data admission off+4*bits+7<=D.
ShorMCPControlCopy is an unchecked primitive-copy draft; its tentative3site/9record
bounds must be checked, not cited. All drafts passed only static import/line/prohibited-token
scans. Main .qppm unchanged; whole Shor remains OPEN8/10.


## 93. Shifted in-place repository milestone validated (2026-09-18)

ShorShiftedInPlaceContracts aggregate1 PASSES4533 jobs,exit0,no stopped workers.
Peak worker4,843,761,664 bytes. validate-shifted-inplace.py PASSES: all127 new exports
from49 published modules accepted;1115 target inputs match the snapshot;3964 manifest
inputs. Sole mismatch remains unrelated main FormalRV.lean, outside this target closure.
Evidence: shifted-inplace-source-validation/ShorShiftedInPlaceContracts.validation.json.
Manifest SHA256:0a7f12d2251fa528f92eae3c89c489511039461edbd148b87fa118eac471a45a.
Build-log SHA256:b8bcb0ea88fefc3acd3373c007c806043d10517b6de6a322e5c7481f61ec9df7.

Warm aggregate is FINISHED; scratch checks may resume. ActualMultiplierSyntax1 PASSES4
clean guards (arbitrary b/w-capture-free actual expression), peak2,381,377,536 bytes.
MCPShapeProbe1 completed diagnostic only: raw target groups as
app encode (app (app copy embedInPlace) (app copy encode)). This differs from the
source's left-grouped suffix. A generic CertifiedLeftRightGrouping proof is now being
checked, based on existing source/target/region composition. No algorithm is reproved.
Named in-place closure is a local arithmetic milestone; whole Shor remains OPEN8/10,
saved .qppm unchanged. Actual-expression wrappers and MCP assembly are ongoing.


## 94. Actual arguments and MCP assembly in progress (2026-09-18)

Whole Shor remains **OPEN, 8/10**. The saved `.qppm` has not changed. This is
local scratch evidence, not a new published whole-program proof.

The arbitrary actual multiplier and in-place call now retain Shor's actual
`tripConst` arguments. The actual in-place body/call, output metadata, and exact
arithmetic error check; the physical-admission wrappers are still checking.
The MCP encoding leaf, its ordinary `r` loop, retained `revRegSwap` and
`encodeAdapter` calls, and the primitive control-copy certificate check.
The copy accounting confirms 3 sites and 9 private records.

Evidence in `FormalRV-certified-compiler-refactor-20260916/evidence`:
- `shor-actual-mcp-checkpoint-20260918.json`: 15 modules, 54 guards, each complete
  exit 0, no rejection, no stopped worker, and source hashes recorded.
- Subsequently checked `ShorMCPEncodeLoopOutputs-1` (4 guards),
  `CertifiedCallEmbed-2` (5), and `ShorMCPControlCopyOutputs-1` (8).
- `CertifiedLeftRightGrouping-1` is included in the index: it composes the
  observed MCP source and target association using existing semantic rules.
- `CertifiedCallEmbed` proves empty scalar substitution and transports retained
  calls by syntax equality with unchanged metadata, rather than inlining them.

Rejected attempts are retained and count for nothing: `ShorMCPControlCopy-1`
used Lean's reserved word `scoped` as an identifier; `CertifiedCallEmbed-1`
needed `MapExpr.idM` unfolded; `ShorActualInPlaceWidth-1` tried to unfold a
well-founded upper-bound function with `simp`. The latter is repaired using the
existing `ExprBounds.upperBound_of_not_free` theorem; attempt 2 is pending.

New scratch drafts: `ShorMCPEntries`, `ShorMCPChildren`, `ShorMCPCall`,
`ShorMCPScalars`. These have NOT yet passed Lean. Do not count them. They use
explicit exits, opaque intermediate record states, and the checked composition
and embedding rules. Remaining sequence: discharge/check these, build the outer
`j` cell/loop, then certify the actual saved normalized syntax and transfer both
source approximation and compiler error. Raw callee closure does not establish
saved-artifact correctness.


## 95. Actual call arguments closed locally; exact emitted copy labels (2026-09-18)

Whole Shor is still **OPEN, 8/10**; no saved artifact changed. Current local
accepted-source index: `evidence/shor-actual-mcp-checkpoint2-20260918.json`,
38 modules / 150 guards, source hashes recorded, full exit-zero checks only.
This supersedes the smaller local index in section 94. It excludes the MCP
body/admission candidates whose source changed after their checks.

The actual-expression in-place call now has checked physical admission, exits,
intervals, exact arithmetic error, record width, binder independence and bounds.
Both encoding call wrappers and all their physical conditions/output metadata
are checked. MCP site and record totals are checked from the component metadata:
`(1912*bits+309)*bits+6` and `(5736*bits+927)*bits+18`.
The outer cell's totals are those plus 6 sites / 18 records.

**Exact-syntax correction:** MCP call attempts 1 and 2 failed the target-body pin.
Standalone CX emission starts its preparation labels at a different raw counter
from the CX nodes embedded in the emitted gadget. Even the first copy has empty
flushes in its raw counter expression. Checking only the `.app` outline missed
these labels. Nothing from the failed call files is counted. Both copies now
come directly from their actual emitted nodes (`ShorMCPBeforeCopy` and
`ShorMCPAfterCopy`); each has a complete seven-guard local check. The body is
being rechecked a third time, and the actual target pin is isolated in
`ShorMCPTargetPin`. This is a syntax correction, not a semantic convention.

For the outer `j` loop, `ShorCellSyntax` pins the actual raw cell and extracts its
exact preparation bases. `ShorCellControlCopyAt` reuses the existing
`ScopedRunAllocation.inline_emitted` theorem for arbitrary raw preparation bases;
its metadata/admission checks pass. No assumption equates different target ASTs.
The source counter and the scoper's fresh addresses are already separated by
that reusable theorem. `ShorCellEntries` and `ShorCellScalars` also check.

Remaining drafts: MCP target call/outputs/width and renewed admission; outer cell
composition/outputs/width/admission; outer ordinary loop; whole-program assembly;
actual saved normalized target/library; final approximate target spec and proof.
The saved normalization and final source-error transport gaps remain real.


## 96. Actual raw modular loop certified (2026-09-18)

The earlier MCP call pin, complete cell, and outer ordinary `j` loop are now closed
in local kernel checks. `ShorActualModularLoop.certificate` indexes the actual
`ShorStatements.modLoopStmt` and the exact second statement extracted from
`ShorCompileStages.resolved`; it uses source fuel 52 and target fuel 160.
Its six guards all pass, with exit 0 and peak 2,701,987,840 bytes. The admission
and metadata checks for the underlying loop also pass (1 and 4 guards).

The complete new dependency set contains 57 checked modules and 208 accepted
guards. Every selected log has exit 0, no rejected/open exports, and no memory
stops; older failed or superseded attempts are excluded. Source hashes and exact
logs are recorded in scratch `evidence/shor-actual-modular-loop-checkpoint-20260918.json`.
The modules are published without overwriting existing Lean files; aggregate
`ShorActualModularLoopContracts` is currently building from a fresh `--target`
snapshot. Aggregate completion and source validation are NOT yet claimed.

For arbitrary admitted parameter environments, the raw modular loop reserves
`((1912*bits+309)*bits+12)*m` private preparation sites and
`((5736*bits+927)*bits+36)*m` private records. Its arithmetic compiler error is
proved zero. The source proof is reused through the compiler/callee certificates;
no quantum algorithm is reproved.

**Scope remains 8/10; whole Shor and the saved `.qppm` theorem are OPEN.**
Remaining: saved normalized gadget bodies/library and program, whole-program
assembly at the actual allocation entries, and final approximate source/spec
transport. Raw and printed widths can be numerically equal while having different
syntax; the loop record allocator uses these expressions. Existing shallow
`AllocatedAssociation` treats loops as opaque and does not close that gap.
No saved artifact or verification marker was changed here.

Next drafts (unvalidated): `AllocatedAssociationWidth.lean` states numeric width,
free-variable and binder-free pitch preservation; `ShorPrintedMCPEncodeLeaf.lean`
uses the actual printed library with the existing normalized-run compiler theorem.
Do not count these drafts before full successful checks.


## 97. Reuse of separately checked quantitative closure (2026-09-18)

Read `HANDOFF_ShorPrintedCompiler_2026_09_18.md`, including its final actual-loop
checkpoint. Its five quantitative files have 19 accepted local exports, ending
at `ShorCellLoop.unit_bounds` and `preserves_suffix_bounds`. Their recorded source
hashes match their checked files, and their copied raw dependencies match this
task's current scratch sources. The full raw-loop bound is `(0,1,1,1)`; it was
already proved in that checkpoint and is reused here, not reproved or recounted.

Integrated the five files with qualified main imports and added aggregate
`ShorActualModularLoopApproximationContracts`. Integration record:
`actual-modular-loop-unit-integration-20260918.json` in this task's scratch root.
This aggregate has NOT yet been snapshotted/built. The ongoing aggregate remains
`ShorActualModularLoopContracts`; adding these separate files does not alter its
input closure. Do not conflate the two validation scopes.

Saved-library drafts now have a dependency queue in
`printed-shor-check-queue-20260918.json`: 13 unvalidated files, comprising shallow
width preservation, actual printed encoding leaf/loop/calls with physical
admission, and normalized shifted carry cells with exact admission reuse.
The queue requires waiting for the raw aggregate and source validation before
checking. The printed controlled-swap leaf uses target fuel 1024 (call 1025),
and carry cells 2048 (call 2049), allowing the renderer's right-nested sequences.
These are sufficient-fuel candidates, not measured minimum limits.

Remaining final obligations and whole-program status are unchanged: saved
arithmetic normalization, QFT at the actual preceding exit, complete target-only
parsed specs/proofs, and fresh saved-file validation. Preserve both approximation
sources. The root saved-file syntax must be checked against the actual final
artifact; a historical candidate or fresh-entry callee is not that theorem.


## 98. Actual raw modular-loop aggregate accepted (2026-09-18 23:23 UTC)

`ShorActualModularLoopContracts`: **4,588 jobs, exit 0**, 208 selected new exports,
none missing/rejected/open. Peak worker memory 4,023,791,616 bytes; no stops.
All 1,170 target inputs match both main and isolated snapshot sources; no
unrecorded inputs or unresolved literal readers. Three unrelated main changes
(`FormalRV.lean`, `QParamQEC/File.lean`, `QParamSys/Parser.lean`) are recorded but
outside this target's closure and were preserved.

Evidence: scratch `actual-modular-loop-source-validation/`
`ShorActualModularLoopContracts.validation.json` and `ReusableCompilation.sources.json`;
build `evidence/shor-actual-modular-loop-contracts-1.log` with memory report.
Manifest SHA256 `4e1f74db635b46b6173b88434d8d6789e03c17c37cfc5b931d3c653ce2e78532`.
Build SHA256 `0659742ef28cf4fd86925e23f8181c82b33982455721d35c64bb6f81e3aac530`.

This promotes the actual raw modular-loop result to a repository-validated milestone.
Whole Shor remains OPEN, 8/10; the saved artifact/spec/proof is unchanged.
The follow-on approximation aggregate includes the five previously checked unit-bound
files and the separately checked printed QFT/readout suffix. Its snapshot/build is
next, with only source-identical absent cache files eligible for reuse and Lake
responsible for verifying their dependency hashes. The normalized arithmetic drafts
remain unvalidated until their separate checks complete.


## 99. Full raw-loop bounds and printed suffix aggregate accepted (2026-09-18 23:34 UTC)

`ShorActualModularLoopApproximationContracts`: **4,645 jobs, exit 0**, 227 selected
exports (208 raw-loop exports plus the 19 reused quantitative exports), none
missing/rejected/open. Peak worker memory 3,320,057,856 bytes; no memory stops.
All 1,227 actual target inputs match main and snapshot; no unresolved readers or
unrecorded target dependencies. Unrelated main changes in `FormalRV.lean` and
`QParamSys/FromSys.lean` are recorded outside the closure and preserved.

Evidence: scratch `actual-modular-loop-approximation-validation/`
`ShorActualModularLoopApproximationContracts.validation.json`, source manifest,
and `cache-reuse.json`; build `evidence/shor-actual-modular-loop-approximation-contracts-1.log`.
The cache transfer used 38 absent source-identical modules; the complete Lake
build then checked dependency hashes and rebuilt where required.
Manifest SHA256 `7cd50d5de3eb9c3775d09e399485062accbc4525af77af22b2451577f912f894`.
Build SHA256 `e76c913d05f5fdca71af846ef311fa85bb498b0036b9ebe8cdd29f405c2ef4f8`.

The actual raw modular statement's full bound is `(0,1,1,1)`, preserving a following
certificate's complete error budget. The printed QFT/readout suffix is included
as a separate checked endpoint. These have NOT been composed into whole Shor.
The actual saved arithmetic certificate and final parsed target specs remain open.

The next direct-check batch has begun. `AllocatedAssociationWidth-1` passes all
three guards with exit 0 (peak 2,047,287,296 bytes); it preserves evaluated width,
free variables, and binder-free pitch under shallow reassociation. It does not
normalize loop bodies. Printed encoding and carry leaf checks are still running;
no result for those drafts is claimed in this checkpoint.


## 100. Printed call association derived; component checks advancing (2026-09-19 UTC)

The printed MCP body is now pinned exactly to shallow normalization of the
certified-block layout (`ShorPrintedMCPTarget.pin`). Printing flattens primitive
copy sequences across parent block boundaries, so the four-block grouping rule
alone was insufficient. This is a syntax fact, not an inferred call convention.

`CertifiedPacket.associate` is now proved from existing retained-call execution,
scoper and allocator rules. No execution constructor or assumed denotation was
added. It preserves admission, all four quantitative bounds, exact resource exits,
evaluated record width and width free variables. Its MCP application `assemble`
pins the exact printed callee body and preserves bounds, but still requires the
child block certificate; it is NOT a completed MCP or whole-program certificate.

The printed encoding leaf/loop/reverse/adapter chain has complete local certificates,
physical admission, exits, width, exactness and unit bounds. Both printed outer
cell copies and inner MCP copies are certified. The three printed shifted carry
leaf kinds, both loop directions and all three parent calls have passed their
certificate/admission checks. Their final metadata/bounds checks are being finished.

At this checkpoint: 39 complete direct-check modules, 109 accepted guards,
all exit 0 without rejected/open exports or memory stops. Pending modules:
ShorPrintedShiftedCarryUnitBounds, ShorPrintedShiftedForwardIntervals.
Machine evidence and source hashes: scratch
`printed-foundations-local-checkpoint-20260918.json`; publication plan:
`printed-foundations-publication-plan-20260918.json`. The normalized modules are
still scratch-only; no repository aggregate result is claimed yet.

Whole Shor remains OPEN, ledger 8/10 unchanged. The saved `.qppm` has not been
edited. Remaining work includes printed arithmetic composition through the real
in-place multiplication, attachment to QFT/readout at actual entry states, and
the final parsed target specifications with approximation retained.


## 101. Printed arithmetic foundations published; aggregate running (2026-09-19 UTC)

All 45 modules in `printed-foundations-publication-manifest-20260918.json` passed
their complete direct checks: **127 exports, no missing/rejected/open guards,
all exit 0, no memory stops**. They are now published in the main checkout with
qualified imports, plus `ShorPrintedArithmeticFoundations.lean`. Existing Lean
files were preserved. The adder call is certified, physically admitted and has
full `(0,1,1,1)` bounds; its printed carry callees have checked allocation summaries.

The fresh snapshot captured 4,137 files, 3,930 modules and 318 stamped readers,
with no unresolved inputs. Evidence directory:
`printed-foundations-source-validation`. Full aggregate build is still running
in the established warm workspace; log:
`evidence/shor-printed-foundations-contracts-1.log`. No aggregate pass is claimed
until the exit code, complete export list and source-hash validation succeed.
Run scratch `validate-printed-foundations.py` after completion.

Next scratch drafts (not counted as proofs): adder outputs/scalars/width/exactness,
`ShorPrintedShiftedCarryCallWidth`, and `ShorPrintedPreparationCells`, `Branches`,
`Loops`, `Call`, `Admission` (the latter names have the common
`ShorPrintedPreparation` prefix). Published dependencies in the new adder drafts
now use main qualified imports to avoid mixing two copies of the same constants.
Preparation drafts cover both masked and constant cells at arbitrary operands;
their checks must wait until the warm aggregate has stopped.

Whole Shor and the saved `.qppm` correctness statement remain OPEN. The saved
artifact is untouched, and ledger 8/10 is unchanged. `ShorPrintedMCPTarget.assemble`
is a proved assembly rule requiring block certificates, not a closed MCP instance.


## 102. Printed arithmetic foundations validated (2026-09-19T01:38:46.598627+00:00)

`ShorPrintedArithmeticFoundations` completed its repository build:
**4,656 jobs, exit 0, all 127 selected new exports accepted**.
No missing, rejected or open export, unresolved literal input, unrecorded target
input, target dependency mismatch, or private snapshot mismatch was reported.
The snapshot contains 4,137 inputs; the target closure has
1,238 inputs. No memory stop occurred; largest observed
worker resident size was 4,291,260,416 bytes.

The checked scope is the 45 published modules plus their aggregate: certificate
transport for shallow statement reassociation, the actual printed MCP body pin
and assembly rule, complete printed encoding calls, actual emitted control copies,
the printed carry-call families, and their admitted adder with full unit bounds.
The raw modular-loop complete-bound wrapper was also checked. The MCP assembly
rule still requires its arithmetic child certificate; it is not a closed MCP.

Evidence is in the scratch workspace's
`printed-foundations-source-validation/ShorPrintedArithmeticFoundations.validation.json`.
The complete build log is `evidence/shor-printed-foundations-contracts-1.log`.

- Manifest SHA-256: `13b599569f72fa70e09cbfcb125559d41d48108d9b2e7ccd463167f4d96c4741`
- Build log SHA-256: `4e42bb8040dbc0b78bebc1cf6d3a9cc5f136349d99ffd20e8710638c99a31101`
- Unrelated main-checkout mismatches recorded by the validator: 6.

Next: check the prepared generic constant/masked preparation family, finish adder
metadata, then compose comparison, modular addition, multiplication and in-place
multiplication in the printed gadget environment. Comparator-copy drafts are also
prepared. These unrun drafts are not included in the 127 exports above.

Whole Shor and its saved `.qppm` correctness statement remain OPEN; ledger 8/10
is unchanged. The saved artifact was not edited. Final closure still requires the
printed whole-program certificate, live-entry QFT/readout composition, and the
mechanical source-spec transfer retaining the proved approximation budget.


## Printed QFT/readout at caller entries validated (2026-09-19T01:54:14.026011+00:00)

`ShorPrintedTailAtContracts` completed its fresh repository aggregate:
**4,292 jobs, exit 0; all 86 new selected exports accepted**.
No missing/rejected exports, unresolved literal inputs, unrecorded target inputs,
or source/snapshot mismatches in the target closure were reported. The snapshot
records 927 inputs; the target closure has
866 inputs. Largest observed worker: 3,609,092,096 bytes;
no memory stops. All 1,537 new Lean lines are under 100 characters.

The actual printed `qftInv(m, 0)` call and following readout now have a composed
certificate at arbitrary incoming site and record cursors, with physical
conditions discharged from stated resource inequalities and freshness facts.
The complete bound is `(phaseError(m), 1, 1, 1)` and its
error fits the saved synthesis-budget expression with the explicit truncation
array supplied. Prefix composition preserves the prefix's complete bound.
Four reusable `CertifiedControlledDrop*` modules contribute 12 of the 86 exports;
the remaining exports certify the actual printed suffix. No algorithm was reproved.

Interfaces, scalar admission conditions, exact exits and debugging traps:
`HANDOFF_ShorQftEntry_2026_09_18.md`. Evidence under scratch
`FormalRV-shor-saved-closure-20260918-849/qft-entry-evidence/`:
`ShorPrintedTailAt.validation.json`, `ReusableCompilation.sources.json`,
`ReusableCompilation.build.log`, its memory report, and `static-check.json`.

- Manifest SHA-256: `e0feba1590420e4206bcfcc6bc39ba564ae182cd4f9c750813447e493e629ad4`
- Build SHA-256: `bd266c2e4d139997a1d8082b31a636d34b95e97a3ed6817a5c133242bc51a6d0`

**Whole Shor remains OPEN; ledger coverage stays 8/10.** The saved `.qppm` was
not edited. Printed arithmetic composition and the final parsed target quantum
and outcome specifications are still required. This suffix certificate is ready
for the actual arithmetic exits; it is not a whole-program certificate.
