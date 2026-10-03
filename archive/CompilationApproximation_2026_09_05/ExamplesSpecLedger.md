# What "prove the spec of every `Examples` program" actually contains

Measured on 2026-09-12 from the files themselves, not from prose. The point of this ledger is
that the remaining work is **not** "more of the same": most of `Examples` states no semantic
spec at all, and the semantic milestone reduces to one program.

## The shape of the directory

`FormalRV/Examples` has 83 directories. **17 carry `.prog`/`.qppm` artifacts**; the other 66 are
Lean-only system/VM/FTQVM demonstrations with no QParamPPM artifact and therefore no
QParamSpecPPM obligation. Those 17 directories hold 31 saved `.qppm` files.

## What each saved `spec program:` block actually states

Columns are counted directly out of the artifact.

### A. Full quantum program spec (`requires` + `assumes` + `ensures` + `outcomes`) — 10 files

| artifact | whole-program endpoint | source premise |
|---|---|---|
| `DJ/DJ.qppm` | `Examples.DJ.CompilationChecks.verified` | assumed (proved separately) |
| `Grover/Grover.qppm` | `Examples.Grover.CompilationChecks.verified` | assumed |
| `Lookup/Lookup.qppm` | `LookupSpecification.verified_program` / `.family` | assumed |
| `PauliCall/PauliCall.qppm` | `PauliCallSpecification.verified_program` | assumed |
| `Pauli/Pauli.qppm` | `PauliSpecification.verified_program` | **discharged** (`PauliLadderSources`) |
| `PauliSeq/PauliSeq.qppm` | `PauliSeqSpecification.verified_program` | **discharged** |
| `PauliLoop/PauliLoop.qppm` | `PauliLoopSpecification.verified_program` | **discharged** |
| `PauliCond/PauliCond.qppm` | `PauliCondSpecification.verified_program` | **discharged** |
| `Shor/Shor.qppm` | **none** | — |
| `Shor/Shor_LP2.qppm` | **none** | — |

**8 of 10 are covered. The two that are not are the two Shor artifacts.**

### B. Deliberately-wrong negative controls — 5 files

`PauliBadAxis`, `PauliBadWire`, `PauliLoopBadBound`, `PauliCondBadPolarity`,
`PauliCallBadArg`. These carry full spec text on purpose and must be **refuted**, not proved;
each is already refuted by `decide` in its unit's `PPMSpecSat.lean`. They are not coverage.

### C. Resource-only program specs — 6 files

`DJ/DJLegacy`, `Grover/GroverLegacy`, `MeasAdder/MeasAdder`, `MeasAdder/MeasAdderLegacy`,
`Lookup/LookupLegacy`, `Shor/ShorLegacy`.

These have **no `assumes` and no `ensures`**, so `ppmSpecSat` and `approxSpecTriple` cannot even
be *stated* from them. The reason is upstream and structural: their sources (`DJ/DJLegacy.prog`,
`Grover/GroverLegacy.prog`, `MeasAdder/MeasAdderLegacy.prog`, `Shor/ShorLegacy.prog`) carry no `spec` block at all,
so the emitter had no semantic clauses to copy and derived only a `resource` line.
`FormalRV/Examples/DJ/PPMResource.lean` already reached and documented this verdict for `DJLegacy`:
"the semantic columns do not exist… so 'prove `DJLegacy`'s spec' is a COUNTING obligation, not a
quantum-semantics one."

`MeasAdder` is the interesting member: its *source* `MeasAdder.prog` does carry a full
proved spec (`Examples.MeasAdder.Proof.measAdder_correct`), but the saved artifact kept only
binders, `requires` and a `resource` row. Transferring its semantics would require the artifact
to be regenerated with its quantum columns — an emitter/artifact change, not a proof.

### D. Library artifacts with no entry point — 4 files

`Cuccaro/cuccaro`, `Gidney/gidney`, `ModMult/modmult`, `Primer/primer`. Their program
`resource` row literally reads `bound: library-no-entry-point`; `primer.prog` has no `program`
block at all. There is no whole-program obligation to state for these — they are gadget
libraries, and their content lives in per-gadget rows.

### E. Test fixtures — 6 files

`QParamPPM/{DJ,ZZmerge,LoopMerge,GadgetLoop}`, `AutomaticRenaming/nested`,
`ContractInputs/parallel_frames`. No source program, no quantum columns; the last two have no
`spec program:` block at all.

## Consequence

The semantic milestone — "prove the spec of every Examples program that states one" — is
**8/10 complete, and the remainder is Shor**. Categories C, D and E cannot be closed by proving
more theorems, because those artifacts do not state a semantic claim; closing them would mean
changing artifacts or emitters, which is a different decision and is not claimed here as proof.

## Two verified blockers found while measuring

**1. `parseQWidth` skips the operator normaliser.** Every expression reader on the `.qppm` path
(`LegacyOperationResources`, `AuthoredResourceColumn`, `SpecErrorSurface`, `SpecParse`) calls
`parseExpr pc (SpecParse.normOps …)`, where `normOps` is `"·" → "*"`. `parseQWidth`
(`QParamSpec/QParamParser.lean:967`) calls `parseExpr` raw. Since the renderer emits `·`, any
program header whose qubit width contains a multiplication is refused. Measured with
`ProbeQWidthMiddleDot.lean`:

| header | `parseQWidth` |
|---|---|
| `program[q: 3·n, c: 3·n+n]:` (the actual `MeasAdder.qppm` line) | refused |
| `program[q: 3*n, c: 3*n+n]:` | accepted |
| `program[q: rec+n, c: rec+n+n]:` (DJ/Grover/Lookup/Pauli) | accepted |

DJ, Grover, Lookup and the Pauli rungs all happen to have no multiplication in their `q:` width,
which is why this has never been hit. It blocks binding `MeasAdder.qppm`'s program contract at
`BoundContract.lean:185`, which is where the fix belongs (`SpecParse` is already imported there).

**2. The resource-only artifacts are unbindable by the spec reader**, by design: `MeasAdderLegacy`
and `DJLegacy` are refused with "spec `program`: no `requires` line". That refusal is correct and
should not be relaxed — a resource-only artifact should be read with the resource-only reader
(`qppm_resource_def`), not by weakening the spec reader.

## Where Shor actually stands

Shor is much further along than "not started", and the pieces are in three different lanes.

- **Source side, closed.** `Audit/Vanilla/RowClose.shor_correct` proves the `shor` program row of
  `Audit/Vanilla/Shor.prog`; `Audit/Vanilla/OutcomesClose.vanillaShor_outcomes_closed` closes
  its `outcomes` column; `Audit/Vanilla/ChainShor.shor_correct_via_chain` is the twin proved from
  the chained `modMulMCP` row rather than the arithmetic layer.
- **The compilation blocker is already removed.** `Audit/Vanilla/CtrlDescend.lean` records that
  `Circ.toQParamPPMAST` refuses **exactly one node** in the whole of `Shor.prog` — the
  `ctrl j:` wrapping `@ shift(m): modMulMCP(…)` — and that `Circ.elimCtrlG` removes that control
  with the gadget calls and the loop still intact, after which the emitter accepts the program.
  Its `#guard`s pin both the original refusal and that a control was the cause.
- **⚠ Correction.** `ShorLegacyResources.shor_row` binds `Shor.qppm` for the **`prepConst`
  gadget**, not for `program`. The program's resource column is *not* proved.
- **Missing:** the `.prog` → `.qppm` transfer of the *quantum assertion* and *outcomes* columns
  for the whole Shor program. That is the remaining semantic gap, and it is the next milestone.

Separately, `FormalRV/Descent/` holds a parametric PPM lowering lane for exactly this program
(`Parametric.lean`, `PPMCompile.lean`, `CoherentPPM.lean`, `SuccessBound.lean`, and the rendered
`SHOR_PPM_PROGRAM.md`), which should be read before any new lowering is written.

---

# Update, 2026-09-12: why the Shor target could not be bound at all

Attacking Shor turned up a defect that blocked its first step, and it is corpus-wide.

## The defect

Four saved artifacts carry an `ensures` spanning two physical lines with the
`within ||.|| <= E` budget appended to the **first** of them:

```
  ensures    {{ |0⟩_q[0, m) ⊗ |0⟩_q[m+bits, …)  within ||.|| <= ((Σ …))
  ⊗ |0⟩_q[…, rec + m) }}
```

`cutWithin` splits at `within`, so the reader takes `((Σ …)) ⊗ |0⟩_q[…] }}` as the error
expression and fails with `cannot parse atom:`. The **entire spec block** is then unbindable, so
`ppmSpecSat` and `approxSpecTriple` cannot be stated for that unit at all.

It struck exactly the headline obligations, the `program` block of four artifacts:

| artifact | affected blocks |
|---|---|
| `Examples/Shor/Shor.qppm` | `program` — repaired |
| `Examples/Shor/Shor_LP2.qppm` | `program` — repaired |
| `Audit/CainXu2026/CainXu2026.qppm` | `cxIQFT`, `program` — still broken |
| `Audit/Gidney2025/Gidney2025.qppm` | `gGradientPrep`, `program` — still broken |

Single-line assertions are unaffected, which is why it went unnoticed. `ensures unspecified …`
legitimately has no `}}` and is not a case of this defect.

## ⚠ A wrong root cause, corrected before it shipped

My first diagnosis blamed `SpecErrorSurface.appendBudget`, which `.map`s over lines and appends
to the line that *starts* the clause. That story is wrong. `appendBudget` is fed
`ParsedRow.bare`, which `readQuantum` builds from `logicalLines …` — lines that are already
joined. Measured directly: `SpecErrorSurface.annotate` on a two-physical-line `ensures` emits

```
  ensures    {{ |0⟩_q[0, m) ⊗ |0⟩_q[m+bits, m + 3) ⊗ |0⟩_q[m + 3, rec + m) }}  within ||.|| <= (budgetE)
```

one joined line, budget after the closing braces. The emitter script's own `annotateQuantum`
joins as well and has a `#guard` for precisely this case, and the OCaml `replace_logical_clause`
joins too.

**Both current emitters are correct; the checked-in artifacts are stale**, produced by an older
emitter. `progc --check Shor` reporting `5047 lines vs 5049` is exactly that two-line delta.
The durable fix is therefore **regeneration of the four artifacts**, not a code change.

## The repair, and what it unblocked

Moving the suffix to the end of the line carrying the closing `}}` is byte-neutral. Applied to
the two Shor artifacts; the two Audit paper artifacts were left untouched because another session
is editing them.

With `Shor.qppm` readable, `ShorClauseTransfer.lean` binds its program block against the
parsed `Audit/Vanilla/Shor.prog` source block and proves, all by `rfl` with axioms `[]`:

- `binders`, `requires`, `assumes`, postcondition ket and `outcomes` are the source's;
- the source is exact (`ensures.bind Assertion.err = none`);
- the target's annotation is exactly the printed synthesis budget, and its outcome column carries
  the conservative probability budget derived from that same expression;
- `ApproximateSpec.SameClauses source target`;
- `target.ensures = source.ensures.map (SpecErrorEmission.assertion (some synthesisBudget) k)` for
  **every** continuity `k`, so the allowance cannot have come from inflating a source allowance.

That is the `preserved-clauses` obligation, one of the target's eight. It is a statement about
the two spec texts; no execution or compiler-correctness claim is made.

`Shor_LP2.qppm` now parses too, but it carries **no `verify` markers** (Shor has eight), so
it is not a compilation-contract artifact and is not counted as covered.

## Still owed for Shor

1. Regenerate the four stale artifacts so they match the current emitters. My repair keeps the
   two-line layout and only moves the suffix, which parses but is not what a regeneration
   produces (a regeneration joins the clause into one line), so `progc --check` still differs.
2. The execution column. Measured on the actual ctrl-eliminated term
   `CtrlDescend.shProgCtrlFree`, the top-level Shor program contains exactly:

   | constructor | count | `buildDraft` |
   |---|---|---|
   | `call` — `nparH`, `!ctl!modMulMCP`, `qftInv`, `measurePhase` | 4 | supported |
   | `forRange` | 1 | supported |
   | `CX` | 2 | supported |
   | `embed` | 1 | **supported since 2026-09-12** |

   No `ctrl` survives (`elimCtrlG` turned it into a call to a generated `!ctl!modMulMCP`
   gadget) and no `forRangeDown` appears at the top level. So the top-level gap was a single
   `.embed` arm.

   **✅ That arm exists and works END TO END, 2026-09-12.**
   `ProbeEmbedFrontend.lean` takes the path all the way through at concrete parameters:
   `ProductionFrontend.build` drafts a program containing a `Circ.embed`, the embedding survives
   into the target, the generated conditions are **discharged**, and an actual
   `ScopedPacketProducer.Checked` certificate comes out of the frontend rather than being
   hand-built. It then repeats the whole thing for `for j: embed (shift 2) …`, which is
   `Shor.prog`'s modmult stage with the callee replaced by a leaf, and that exercises the
   loop-binder side condition the generalisation forced out. Nine theorems, all
   `#verify_clean`-accepted, including a negative control showing the unembedded program compiles
   to a different target.

   ⚠ **This is not Shor.** Shor's embedded body is a `call` into a 46-gadget environment and its
   target is a five-thousand-line artifact. What is shown is that the *path* is closed and that
   the obligations it emits are the provable kind; the obligations Shor itself emits are a
   different order of magnitude and have not been attempted.

   **✅ AND SHOR PASSES EVERY COMPILER STAGE, pinned by `#guard` in `ShorCompileStages.lean`.**
   `ProductionFrontend.build` begins with `ProductionCompile.compileAt`, which is three passes.
   Measured on the ctrl-eliminated program:

   | stage | result |
   |---|---|
   | 1 `Circ.toPPMPending` | accepts |
   | 2 `Synthesis.resolve` (truncating) | accepts |
   | 3 `ScopedCalls.inlineAt` | accepts, at fuel > 64 |

   So the compiler is **not** a blocker for Shor. Two facts fall out of the measurement and are
   pinned rather than written down:

   1. **A Shor `Context` needs `tf` in `(64, 128]`.** Every `Context` in this lane sets `tf := 64`
      and that is not enough: Shor's call tree is deeper. At `64` the frontend simply returns
      `none` and nothing says why.
   2. **⚠⚠ The synthesis policy must be applied to the gadget ENVIRONMENT as well as the program.**
      `Synthesis.resolve` handles the program, `Synthesis.resolveGadgets` the environment. Resolve
      only the program and stage 3 refuses, because `qftInv` keeps three `ppmRot` nodes and
      `ScopedCalls.inlineAt` rejects that constructor.

   ⚠⚠ **I FIRST READ (2) AS A BLOCKER AND WROTE IT UP AS ONE.** It is not. A `ppmRot` is a
   *synthesis request*: `Synthesis.resolve`'s first arm hands it to the policy and `truncate`
   replaces it with `.nop`. An environment that never saw the policy is an inconsistent input, and
   a real `Context`'s `pgs` comes from the saved `.qppm`, which the emitter already resolved. What
   made the wrong reading easy is that the program's own census of refused nodes is all zeros —
   the refused nodes live in a callee and surface only when the scoper inlines. Both halves are
   now guarded so the trap stays visible.

## Honest scope for "close Shor"

Three things stood between here and a proved `Shor.qppm` program spec. Two are now closed and
the remaining one is the bulk.

**What is established, each by build rather than argument:** the source half
(`ShorSourceRow`, both parsed columns from the `SourceAt` premise), the target's clause text
(`ShorClauseTransfer`), the embed path end to end (`ProbeEmbedFrontend`, draft plus discharged
conditions plus a producer certificate), and that Shor passes every compiler stage
(`ShorCompileStages`, at `tf > 64` and with the environment resolved).

0. ⚠ **Two context settings Shor needs that no example in this lane uses**, both pinned:
   `tf` must be in `(64, 128]`, and the target gadget environment must be run through
   `Synthesis.resolveGadgets` under the same policy as the program. Get either wrong and the
   frontend returns `none` with nothing saying why.
1. ~~**The draft automation**~~ — **CLOSED 2026-09-12**, by the `Draft`-parameter design above,
   not the `Context`-field one. `buildDraft` emits `Circ.embed`; aggregate green at 9,296 jobs.
2. **Discharging Shor's generated conditions.** This is the bulk. `draft.conditions` for the
   whole program expands to, per leaf, run certificates with wire bounds and distinctness,
   allocation inequalities separating ancillas, records and the parity wire, fuel bounds, and
   backend checks for the rotations `qftInv` has synthesised — all in terms of `m`, `bits`, `N`,
   `rec` and `dim`. For the four Pauli rungs this was about six lines of tactics each. For
   Lookup, a far simpler program than Shor, `PROGRESS.md` records roughly fifteen milestones to
   reach the equivalent point.
3. ~~**The transport**~~ — **the source side is done** (`ShorSourceRow.shor_source_columns`,
   above). What remains of this step is only the target side: feeding those two columns through
   `Generated.exact_source` and `SpecificationCompletion` once steps 1 and 2 produce a
   `Generated` for Shor at all.

Step 2 is why this is not a one-session task. Nothing above is a guess about difficulty: it is
the same ladder Lookup climbed, against a program with four gadget calls, a symbolic loop, an
embedding and a synthesised inverse QFT.

## ⚠⚠ THE TACTIC, NOT THE ARCHITECTURE — and then ONE CALL

Before step 2 can start, `ProductionFrontend.build` has to return `some` for the program. `build`
is `noncomputable` (`Draft.bounds` lands in the reals), so that cannot be `#guard`ed and has to
reduce. Two findings, in order.

**1. The tactic, not the architecture.** Attempted with `by rfl`, the whole program reached 32 GB
without finishing and I recorded that as "the endpoint architecture is reduction-bound". ⚠ Wrong.
`rfl` runs the elaborator's `whnf` first and only then hands the kernel a `refl`;
`qppm_kernel_rfl` builds the `refl` directly and defers everything. Same goal, one `qftInv` call:

| tactic | peak working set | result |
|---|---|---|
| `rfl` | > 8 GB | killed, no result |
| `qppm_kernel_rfl` | 2.8 GB | finishes |

**2. The cost is one call.** The program decomposes into four right-nested statements, written out
and pinned against the artifact in `ShorStatements.lean` (`shor_decomposes`, one `rfl`, 2.2 GB).
Drafting them separately — the compositional route `QromLocalQuantumDrafts` uses for QROM:

| object | peak | result |
|---|---|---|
| `nparH`, `qftInv`, `measurePhase` statements | < 3 GB each | **draft** (`ShorDraft.lean`) |
| the modmult loop statement | > 8 GB | exceeds the build budget |
| the embedded `!ctl!modMulMCP` call **alone** | > 20 GB | exceeds even a raised limit |
| the whole program in one reduction | > 22 GB | exceeds even a raised limit |

★ So three of Shor's four statements draft, and **the entire remaining cost is one call**: the
controlled twin `ctlClose` generated from `modMulMCP`. That twin is `modMulMCP`'s whole call tree —
`modMulInPlace`, `modMulConst`, `cAddModN`, `condAdd`, `adder`, `majChain`, `MAJ` — with a control
added to every gate, and `ScopedCalls.inlineAt` inlines all of it.

⚠ **So the obstacle is call-preserving scoping, not drafting.** The project's own requirement is to
preserve gadget-call structure and lower only local gadgets. The scoper inlines unconditionally,
which is what turns this one call into an object no reduction can handle. That is the next design
question for Shor, and it is a different one from everything closed above.


## Framework consolidation, 2026-09-14

Two pieces of the lane's own scaffolding, both aimed at the cost of adding the *next* program
rather than at Shor specifically.

**1. `qppm_discharge_conditions`** (`QParamSpecPPM/ProductionConditions.lean`). Twenty-one files
hand-rolled the same skeleton after `qppm_reduce_conditions`: split every conjunction and binder,
then close each leaf by `rfl`, `decide`, arithmetic over the program's own definitions, or a
recovered Boolean gate check. Only the last varies, so that is the one argument.

**Converted as a drop-in check, and the aggregate rebuilds at 9,296 jobs:** `PauliSpecification`
(plain gate check), `PauliSeqSpecification` (merged run, whose leaves reduce to a Boolean
*conjunction*), and both condition proofs in `ProbeEmbedFrontend`. Six lines per program become
one.

⚠⚠ **NOT the loop shape.** `PauliLoopSpecification` and `PauliCondSpecification` still spell their
last branch out, and I reverted an attempt to convert them. Their leaves carry the trip bound as
an anonymous hypothesis, and closing one needs a *narrower* simp set at that hypothesis than the
caller's full argument list: adding the context definition leaves `omega` unable to use it. The
tactic keeps an attempt at that shape because it costs nothing when it fails, but it is not
claimed to cover it.

⚠ It is a packaging of what those files already did, not a stronger tactic. A goal the old
skeleton could not close, this one cannot either. The gain is that an improvement to the skeleton
now reaches every caller at once — and that the one shape it does not cover is now written down
rather than rediscovered.

**2. `CompileDiagnostics`** (`QParamSpecPPM/CompileDiagnostics.lean`). `compileAt` returns
`Option`, so a mis-assembled `Context` is indistinguishable from an unsupported program. Both ways
I got this wrong on Shor were silent, and neither was a property of the program:

| mistake | what it looked like |
|---|---|
| `Context.pgs` never run through `Synthesis.resolveGadgets` | the scoper refusing, inside a callee, with the program's own nodes clean |
| `Context.tf = 64`, the value every example uses | the frontend returning `none` |

`diagnose` names the refusing pass and distinguishes those two from a genuine structural refusal.
`diagnose_silent_iff` pins it to `compileAt`'s own verdict, and it holds by construction because
the diagnosis defers to that predicate instead of re-implementing the three passes. It is
exercised on all three real contexts in `ShorCompileStages.lean` — a diagnostic nobody has run
against a real failure is untested.

---

## Update, 2026-09-14: retained target calls have explicit semantics

The user selected **explicit gadget-environment call semantics**. That design question is
answered. The implemented route and exact remaining work are in `HANDOFF_ShorQppm.md` §9.

`CitedCallSemantics` now interprets identity calls by checked lookup and substitution into the
declared target body. `embed` supplies shifted placement. Every derivation is proved adequate
to the existing scoped execution; allocation states and the resulting channel are unique.
Ancilla names are private to calls; record bindings retain the existing allocator's behavior.

`CitedCallPacket`, `CitedCallProducer`, `CitedCallDraft`, `CitedCompile` and
`CitedCompilerCorrectness` provide compositional certification and actual compiler endpoints.
The new call rule ties the child to both declared bodies and preserves its approximation error.
Exact and approximate source-spec transport reuse the existing proved theory.

### What the successful aggregate checks

- Nested and repeated production Hadamard calls, with discharged conditions and advancing
  ancilla/measurement allocation cursors.
- Argument substitution, nonzero embedding, symbolic loops of calls, missing-name and
  wrong-arity refusals, and unconditional body checking at zero loop trips.
- A symbolic-depth truncated rotation whose nonzero error survives the call and compiler
  endpoint. This is a leaf-level approximation witness, **not Shor's total error proof**.
- The saved `PauliCall` program: generate only its declared callee body, assemble a retained
  caller draft, discharge its conditions, then derive its parsed target quantum spec from its
  original source-spec premise. Spatial assumptions match the existing endpoint. This is an
  alternate route for an already-covered program.
- Shor's actual retained compiler result: **89 nodes, four calls**, including
  `!ctl!modMulMCP`. This is syntax provenance; no Shor draft or target spec is asserted.

### Validation

| check | result |
|---|---|
| `CitedCallContracts` | **4,066 jobs, 0 errors** |
| `cited-call-contracts` milestone | **51 exports, none missing or rejected** |
| manifest | **2,909 inputs; 735 actual target inputs** |
| source provenance after build | **0 mismatches**, main checkout and warm workspace |
| 13 new Lean files | all lines under 100 characters; no prohibited proof escapes |

The 51 exports are this milestone's own set, distinct from the previous Shor milestone's 50.
The existing `validate_checked_calls.py` now registers `cited-call-contracts`; its checks were
reused without relaxing validation. Final evidence is in
`C:/Users/yezhu/.codex/scratch/FormalRV-cited-calls-20260914/evidence/`:
`CitedCallContracts.validation.json`, `ReusableCompilation.build.log`,
`ReusableCompilation.sources.json` and `ReusableCompilation.source-check.json`.
The final aggregate ran after the targeted snapshot, with two Lean threads and `-M 8000`.
No comprehensive peak-memory measurement was taken.

### Coverage does not increase

The ledger's **8/10** count is unchanged. **Shor's `.qppm` whole-program correctness statement
still does not exist.** The remaining work is automatic callee-certificate selection, reusable
layout summaries for loops, Shor's generated conditions, and the total truncation bound against
the printed `synthEps` budget. The old production frontend still inlines, the new draft layer is
an assembly interface, and `LoopLayout` still needs unconditional body syntax evidence.

No `.qppm` artifact or `verify` marker was changed by this session. Existing public interpreters
and the unused `PendingCertificate.Certificate.call` were not changed. No algorithm proof was
redone, no existing Lean statement was weakened, and nothing was committed.


## 2026-09-14: Shor small callees and explicit truncation-array inputs

**Whole-program Shor remains open; the corpus count stays 8/10.** No saved `.qppm` obligation
was added or declared verified by this continuation.

Closed locally:

- Certificate-directed frontend selects exact declarations and refuses inlining fallback for calls.
- The loop-binder condition tactic gap is closed. Existing Pauli loop and branch condition proofs
  now use `qppm_discharge_conditions` with their original statements.
- Actual Shor `nparH` and `measurePhase` retained calls have symbolic-size, discharged allocation
  conditions and zero-error compiler endpoints using the resolved Shor gadget environment.
- The explicit truncation array respects the compiler request exponent shift. The saved Shor rung
  expression evaluates to the proved local error; its inputs are supplied and value is real and
  nonnegative. This is not the total Shor error proof.

| check | result |
|---|---|
| `ShorClosureContracts` | **4,077 jobs, 0 errors** |
| `shor-closure-contracts` milestone | **103 exports, none missing or rejected** |
| manifest | **2,919 inputs; 753 actual target inputs** |
| source provenance | **0 mismatches**, main checkout and warm workspace |
| new/touched core and Shor Lean files | all checked lines under 100 characters |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-closure-20260914/evidence/`:
`ShorClosureContracts.validation.json`, `ReusableCompilation.build.log`, and
`ReusableCompilation.sources.json`. Pre-edit backups are in the sibling `before` directory.
Earlier failed diagnostic builds remain in `ShorClosureContracts.build.log`; the validated final
aggregate is **`ReusableCompilation.build.log`**. The Hadamard endpoint needed a local heartbeat
limit of 800,000; the build retained `LEAN_NUM_THREADS=2` and `-M 8000`. Sampled memory stayed below
4 GB for the observed Shor worker; no comprehensive peak-memory measurement was taken.

The measured H allocation is three ancillas and nine allocator record slots per iteration.
Do not replace nine by the six operations in the saved measurement-count row.

Remaining: modular-multiplication and inverse-QFT callee families; opaque loop layout summaries;
retained-call structural frontend coverage; tight composition against the saved additive error
budget; and the full target specification, resource, cleanliness and outcome obligations.
The current composer carries amplification factors, so positivity of each local rotation bound
alone does not prove the whole printed sum.

No algorithm was reproved, no existing theorem statement was weakened, and no proof escape was
introduced. Nothing was committed. Handoff section 10 records the exact continuation points.


## 2026-09-14: reusable retained-call layouts for the three audits

**Framework milestone; whole-program Shor remains open and corpus coverage stays 8/10.**
No saved `.qppm` correctness obligation or verify marker was added.

New compositional scope/allocation summaries feed the existing semantic loop consumer. Typed
layout catalogs now drive retained-call branches and both ascending loop associations through
actual compiler endpoints. The branch regression retains a positive, arm-dependent error.
Repeated allocating calls and zero-trip missing-callee refusal are checked as well.

| check | result |
|---|---|
| `CitedLayoutContracts` | **4,084 jobs, 0 errors** |
| `cited-layout-contracts` milestone | **147 exports, none missing or rejected** |
| provenance | **2,926 manifest inputs; 760 target inputs; 0 mismatches** |
| cited core/audit Lean line lengths | **20 files, all lines under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-layouts-20260914/evidence/`, specifically
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json` and
`CitedLayoutContracts.validation.json`. Backups are in the sibling `before` directory.

Reusable method and the three consumers: `FormalRV/QParamSpecPPM/CitedCompilation.md`.
Handoff section 11 records the completed scope and continuation points. Actual modular/QFT
callee families, descending/measured retained-call production, total approximation budgets and
whole parsed target specifications remain open. Expanded witnesses are hidden behind summaries;
end-to-end scaling on large hierarchies has not yet been measured or proved.


## 2026-09-14: descending retained-call compiler contracts

**Framework coverage only; corpus coverage stays 8/10 and whole-program Shor remains open.**
The reusable descending semantics and backward packet now compose calls in real reverse order,
with earlier-interval preservation and the full error recurrence. Both exact and positive-error
examples reach the actual compiler endpoint. The latter proves its finite sum from the local
unit-amplification theorem. A separate allocating-call fixture checks nonzero binder/final cursors.

| check | result |
|---|---|
| `CitedDownContracts` | **4,096 jobs, 0 errors** |
| `cited-down-contracts` | **169 exports, none missing or rejected** |
| provenance | **2,937 manifest inputs; 772 target inputs; 0 mismatches** |
| new/touched Lean line lengths | **7 files, all lines under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-down-20260914/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`,
`CitedDownContracts.validation.json`. Backups are in the sibling `before` directory.

Handoff section 12 and `FormalRV/QParamSpecPPM/CitedCompilation.md` describe the integration.
Still required: automatic descending drafting with stronger callee certificates, retained
measured-guard rules, actual audit callee-family instances, total program error budgets, and
complete saved target specifications. No `.qppm` or verify marker was changed. No algorithm was
reproved and no existing statement was weakened. Nothing was committed.

## 2026-09-14: automatic descending retained-call drafting

**Framework milestone only; whole-program Shor remains open and corpus coverage stays 8/10.**
The typed backward draft/frontend now selects retained callees and descending layouts, carries
past-interval preservation, and exposes actual compiler and exact/approximate source-spec
transport endpoints. A guarded adapter reuses the existing call-free backward producer only
when generated guards are empty. The allocating Hadamard regression proves its 5..14 record
interval and zero error; the descending phase regression retains its positive finite error sum.

| check | result |
|---|---|
| `CitedDownDraftContracts` | **4,124 jobs, 0 errors** |
| `cited-down-draft-contracts` | **201 exports, none missing or rejected** |
| provenance | **2,962 manifest inputs; 800 target inputs; 0 mismatches** |
| new/touched Lean line lengths | **7 files, all lines under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-cited-down-draft-20260914/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`,
`CitedDownDraftContracts.validation.json`. Backups are in the sibling `before` directory.

Handoff section 13 records the next work: mixed backward retained-call structures, measured
guard preservation, actual audit callee families, complete program approximation budgets, and
saved target specifications. No `.qppm` or verify marker changed. Existing quantum proofs were
reused and no existing statement was weakened. Nothing was committed.


## 2026-09-14: actual Shor inverse-QFT compiler endpoint

**Actual callee integration; whole-program Shor remains open and corpus coverage stays 8/10.**
The actual `qftInv` body now has a compiler-correctness theorem with all generated conditions
discharged. Exact ancilla/record counts are `3*n + 9*(n/2)` and `9*n + 27*(n/2)`.
The shared producer now handles truncated controlled-Rz with positive error. The actual inner
phase ladder has a finite error sum and a proved comparison with its supplied printed allowances.

| check | result |
|---|---|
| `ShorQftContracts` | **4,128 jobs, 0 errors** |
| `shor-qft-contracts` | **243 exports, none missing or rejected** |
| provenance | **2,985 manifest inputs; 804 target inputs; 0 mismatches** |
| new Lean files / added Lean lines | **all strictly under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-qft-20260915/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`,
`ShorQftContracts.validation.json`. Backups are in the sibling `before` directory.

The endpoint retains the full generated error bound. Its comparison with the saved whole-QFT
budget is still open: the intervening allocating H/swap amplification cannot be dropped.
This bounded QFT route scopes `swapW`; it does not prove large retained-hierarchy scalability.
Full Shor and the three audits' saved target specs are still open. No `.qppm` or verify marker
changed. Handoff section 14 records the precise remaining work and the reduced-expression traps.
Existing quantum proofs were reused; no existing statement was weakened. Nothing was committed.

## 2026-09-14: Shor controlled leaf compiler frontier

**All six call-free controlled leaves have compiler endpoints; whole-program coverage stays
8/10.** The actual swap, three carry and two preparation declarations have zero local
compilation error under explicit physical hypotheses. The three carry declarations also
have backward certificates preserving earlier private records. The environment census proves
21 controlled declarations, six leaves, and no missing direct child.

| check | result |
|---|---|
| `ShorControlledContracts` | **4,158 jobs, 0 errors** |
| `shor-controlled-contracts` | **301 exports, none missing or rejected** |
| provenance | **3,009 manifest inputs; 834 target inputs** |
| source mismatches | **0** |
| preparation conditions | **23 seconds using existing `qppm_solve_closed`** |
| eight new Lean files / added tactic lines | **all strictly under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-hierarchy-20260915/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorControlledContracts.validation.json`. The validator reports success.

These instances use formal arguments and zero initial scope/cursor/offset. Caller-dependent
families, retained hierarchy composition, full-program budgets and saved Shor/audit target
specifications remain open. Exact local error does not establish unit amplification.
No `.qppm` or verify marker changed. Handoff section 16 records the next step, the successful
reuse of the closed-condition solver, and failed reduction/memory experiments. Nothing committed.

## 2026-09-14: full Shor inverse-QFT printed approximation budget

**The full generated QFT budget gap is closed; whole-program coverage stays 8/10.**
The actual compiler endpoint now carries the printed synthesis budget, evaluated with the
proved truncation-error array. The comparison includes allocating H cells and swap reversal.
The shared frontend automatically selects proved unit amplification for eligible post-merge
frame/quarter runs. Remaining primitive depths keep the existing conservative route.

| check | result |
|---|---|
| `ShorQftBudgetContracts` | **4,138 jobs, 0 errors** |
| `shor-qft-budget-contracts` | **270 exports, none missing or rejected** |
| provenance | **2,992 manifest inputs; 814 target inputs** |
| private / target dependency mismatches | **0** |
| unrelated main-checkout mismatch | `QParamSpecSys/SharedSource.lean`; left untouched |
| new Lean files / added Lean lines | **all strictly under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-qft-contraction-20260915/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorQftBudgetContracts.validation.json`. The validator reports success.

The retained modular hierarchy, remaining whole-program budgets, and saved target quantum and
outcome obligations for Shor and the three audits are still open. No `.qppm` or verify marker
changed. Handoff section 15 records the exact scope, next steps and evaluator traps.
Existing quantum proofs were reused; no existing statement was weakened. Nothing was committed.

## 2026-09-15: retained controlled register-reversal parent

**The actual `!ctl!revRegSwap` parent now has a compiler endpoint for symbolic register
sizes and locations.** It composes retained controlled-swap calls under explicit disjointness,
control separation and resource capacities. Local compilation error is zero. The shared
`assembleChecked` constructor is proved equal to the existing optional loop assembler's
accepted result, for both loop associations.

| check | result |
|---|---|
| `ShorParentContracts` | **4,163 jobs, 0 errors** |
| `shor-parent-contracts` | **317 exports, none missing or rejected** |
| provenance | **3,014 manifest inputs; 839 target inputs** |
| source mismatches | **0** |
| final sampled worker peak | **below 3.1 GiB; no watchdog stops** |
| five new Lean files | **all lines strictly under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-parents-20260915/evidence/`:
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorParentContracts.validation.json`. The validator reports success.

One retained parent is closed above the six leaves. Arbitrary parent entry-state families,
the remaining modular hierarchy, full-program budgets and saved Shor/audit target statements
remain open. Coverage stays 8/10; no `.qppm` or verify marker changed. Handoff section 17
records the scope, assembly-comparison trap and next parent targets. Nothing committed.

## 2026-09-15: retained carry parents and backward/forward composition

**Three additional retained parents are closed:** `!ctl!majChainInv`, `!ctl!umaChainRev`,
and `!ctl!swapAccMult`. The frontier is six controlled leaves and four controlled parents.
Whole-program coverage remains **8/10**; Shor's saved target specification is still open.

| check | result |
|---|---|
| `ShorChainContracts` | **4,174 jobs, 0 errors** |
| `shor-chain-contracts` | **364 exports, none missing or rejected** |
| provenance | **3,025 manifest inputs; 850 target inputs; no mismatches** |
| sampled worker peak | **below 3.7 GiB; no watchdog stops** |

The shared adapter now composes backward certificates into forward drafts without dropping
error or amplification. A mixed loop/X regression proves that positive truncation error survives
to the actual compiler endpoint. Offset-aware local backward runs reuse the existing run proof;
the regression covers symbolic caller positions and automatic compilation of an embedded
allocating H run. All generated physical conditions are discharged in the validated consumers.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-chains-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorChainContracts.validation.json`. Handoff section 18 records exact scope and compiler-shape
traps. Actual caller families, higher arithmetic composition, whole-program budgets and saved
target obligations remain open. No `.qppm` or verify marker changed. Nothing committed.

## 2026-09-15: controlled carry leaves at symbolic caller positions

The three controlled carry leaves now share a backward certificate family over data offsets,
ancilla sites, record cursors, capacities and arbitrary caller environments. The actual callee
declarations are selected from the source/resolved target environments. All generated conditions
are discharged from physical wire bounds/separation and the 103-site/309-record capacity bounds.
Formal argument syntax, 16/128 fuels and empty incoming maps remain fixed; higher parent
composition and saved whole-program target specifications are still open. Coverage stays **8/10**.

| check | result |
|---|---|
| `ShorCallerContracts` | **4,177 jobs, 0 errors** |
| `shor-caller-contracts` | **368 exports, none missing or rejected** |
| provenance | **3,028 manifest inputs; 853 target inputs; no mismatches** |
| new draft / conditions | **66 seconds / 53 seconds** |
| sampled worker peak | **below 2.7 GiB; no watchdog stops** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-callers-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorCallerContracts.validation.json`. Handoff section 19 gives the exact family boundary and
next composition work. No algorithm reproof or saved `.qppm` change. Nothing committed.

## 2026-09-15: retained ascending majority chain

The actual `!ctl!majChain` parent now has a compiler endpoint with retained `!ctl!MAJ` calls,
symbolic trip counts, discharged physical conditions and zero local compilation error.
The frontier is six controlled leaves and five controlled parents; whole-program coverage stays
**8/10**. The adder, higher arithmetic, full-program budgets and saved target specs remain open.

`CitedAllocationSummary.run` supplies symbolic allocator witnesses from the existing allocator
theorem. The majority consumer proves its actual scoped-body equality and uses this shared
constructor. Exact cursor syntax and the numerical record pitch are checked separately: the
pitch evaluates to 309 but is stored as nested additions, not the literal 309.

| check | result |
|---|---|
| `ShorMajorityContracts` | **4,182 jobs, 0 errors** |
| `shor-majority-contracts` | **385 exports, none missing or rejected** |
| provenance | **3,033 manifest inputs; 858 target inputs; no mismatches** |
| final sampled worker peak | **below 3.1 GiB; no watchdog stops** |
| five new Lean files | **all lines strictly under 100 characters** |

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-majority-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorMajorityContracts.validation.json`. Handoff section 20 records the actual adder composition
step and the rejected literal-pitch claim. No algorithm reproof, `.qppm` edit, verification-marker
change or commit.

## 2026-09-15: actual controlled adder from retained parent calls

The actual `!ctl!adder` compiler endpoint is closed by composing the ascending majority parent
with the descending UMA parent at its actual exit positions. Generated conditions account for
both chains: D + 206*n <= R and R + 618*n <= M, alongside data/control/scratch separation.
The common record boundary is proved. Both parent calls remain retained; no algorithm is reproved.

| check | result |
|---|---|
| `ShorAdderContracts` | **4,186 jobs, 0 errors** |
| `shor-adder-contracts` | **400 exports, none missing or rejected** |
| provenance | **3,037 manifest inputs; 862 target inputs; no mismatches** |
| final sampled worker peak | **below 3.8 GiB; no watchdog stops** |
| four new Lean files | **all lines strictly under 100 characters** |

The endpoint uses explicit source/target fuels 20/130; it does not assert saved-artifact
verification at the default fuel. Formal arguments and root entry positions remain fixed.
Zero local error retains amplification bounds. Six controlled leaves and six controlled parents
now have endpoints; whole-program coverage remains **8/10**. Conditional addition and the higher
hierarchy, complete error budgets, and saved Shor/three-audit target specifications remain open.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-adder-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorAdderContracts.validation.json`. Handoff section 21 records the composition pattern and
next substitution/entry-state requirements. No `.qppm` or verify marker changed. Nothing committed.

## 2026-09-15: controlled conditional addition and reusable caller composition

The actual `!ctl!condAdd` compiler endpoint is closed: masked preparation, renamed adder,
then masked preparation at the accumulated positions. All three calls remain retained.
Admission includes D + 248*bits <= R and R + 744*bits <= M, plus physical separation.
The endpoint uses source/target fuels 23/133 and proves zero local compilation error.

The reusable additions are symbolic carry-loop bounds and entry positions, explicit body/entry
transport through the existing call rules, and locally opaque stage interfaces for composition.
The latter resolves a measured elaboration timeout without changing the proof obligations.

| check | result |
|---|---|
| `ShorCondAddContracts` | **4,195 jobs, 0 errors** |
| `shor-cond-add-contracts` | **428 exports, none missing or rejected** |
| provenance | **3,077 manifest inputs; 871 target inputs; no mismatches** |
| final sampled worker peak | **below 3.7 GiB; no watchdog stops** |
| nine new Lean files | **all lines strictly under 100 characters; no proof escapes** |

Six controlled leaves and seven controlled parents now have endpoints. Whole-program coverage
remains **8/10**. Formal arguments and root positions remain fixed at this endpoint; generic
substitution transport is not proved. Higher arithmetic, full approximation budgets, and saved
Shor/three-audit target specifications remain open. No `.qppm`, verify marker or algorithm proof
changed. Nothing committed.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-carry-parents-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorCondAddContracts.validation.json`. Handoff section 22 records the measured failures,
the successful opacity fix, exact scope, and the next actual constant-substitution caller.

## 2026-09-15: controlled conditional subtraction with actual complement arguments

The actual `!ctl!condSub` compiler endpoint is closed. It retains the `!ctl!condAdd` call with
`2^bits-N`, checks both instantiated bodies, and composes its three stages. The adder draft is
reused through the new exact-entry transport adapter; its loop proof is not copied. Admission
is checked under the actual N environment, including D + 248*bits <= R and R + 744*bits <= M.

| check | result |
|---|---|
| `ShorCondSubContracts` | **4,201 jobs, 0 errors** |
| `shor-cond-sub-contracts` | **445 exports, none missing or rejected** |
| provenance | **3,093 manifest inputs; 877 target inputs; no mismatches** |
| final sampled worker peak | **below 3.7 GiB; no watchdog stops** |
| six new Lean files | **all lines strictly under 100 characters; no proof escapes** |

The endpoint uses explicit source/target fuels 24/134 and proves zero local compilation error
within the unchanged quantitative framework. Six controlled leaves and eight controlled parents
now have endpoints; whole-program coverage remains **8/10**. Higher caller instantiations,
complete approximation budgets, and saved Shor/three-audit target specifications remain open.
No `.qppm`, verify marker or source algorithm proof changed. Nothing committed.

The dominant measured step was the substituted final preparation (653 seconds); the enclosing
compiler module took 168 seconds. Evidence is in
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-condsub-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorCondSubContracts.validation.json`. Handoff section 23 records exact scope and the next
comparison-parent dependencies.

## 2026-09-15: constant comparison and exact pending-run composition

The actual `!ctl!compareConst` compiler endpoint is closed. It certifies all five stages:
complement-constant preparation, majority, carry-to-flag copy, inverse-majority and unpreparation.
Admission includes D + 212*bits + 21 <= R and R + 636*bits + 63 <= M, with all four shared
record boundaries proved. It uses explicit source/target fuels 23/133 and zero local compiler error.

Reusable additions address three concrete boundaries: checked carry recursion capacities,
preservation of incoming record-name maps, and different source/target sequence grouping at
pending-run flushes. Packet-backed assembly reuses the existing producer and compiler theory;
it changes neither target semantics nor error/amplification formulas. The copy block is taken
from the actual resolved parent, including the compiler's resource-index expressions.

| check | result |
|---|---|
| `ShorCompareContracts` | **4,212 jobs, 0 errors** |
| `shor-compare-contracts` | **480 exports, none missing or rejected** |
| provenance | **3,149 manifest inputs; 888 target inputs; no target/private mismatches** |
| final sampled worker peak | **below 3.4 GiB; no watchdog stops** |
| eleven new Lean files | **all lines strictly under 100 characters; no proof escapes** |

The audit records one unrelated main-tree change to `Examples/CompilerExport/GeneratedCallEntry.lean`,
outside this target's dependency closure. It was preserved; validation passed. The final compiler
module took 263 seconds. No `.qppm`, verify marker, source algorithm proof or commit changed.

The frontier is six controlled leaves and nine controlled parents. Whole-program coverage stays
**8/10**. The sibling `ctrlCompare`, higher caller instantiations, full approximation budgets and
saved Shor/three-audit target specifications remain open. Handoff section 24 records the failed
assumptions, their checked fixes, exact scope and next sibling's control/flag roles.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-carry-capacity-20260915/evidence/`, including
`ReusableCompilation.build.log`, `ReusableCompilation.sources.json`, and
`ShorCompareContracts.validation.json`.


### 2026-09-15: actual controlled masked comparison and packet conditional assembly

Closed `ShorCtrlCompare.compiler_correct` for the retained `!ctl!ctrlCompare` call.
All five stages, actual body pins, record boundaries and generated admissions are checked,
with the original ctrl, output flag and compiler-added control kept distinct. Reused the
existing carry capacities, map-preserving inverse and mixed source/target sequence grouping.
The new `CitedPacketBranch.ite` reuses the existing proved conditional rule and preserves
selected-branch error/amplification; it does not itself close the next caller.

| check | result |
|---|---|
| `ShorCtrlCompareContracts` | **4,220 jobs, 0 errors** |
| `shor-ctrlcompare-contracts` | **499 exports, none missing or rejected** |
| provenance | **3,168 manifest inputs; 896 target inputs; no target/private mismatches** |
| sampled peak | **initial proof build below 3.7 GiB; final replay below 2.1 GiB** |
| eight new Lean files | **all lines under 100 characters; no proof escapes** |

One unrelated main-tree `Audit/Gidney2025/Resource/Qft.lean` change was preserved and recorded
outside the target closure. No watchdog stops. The suffix took 800s and the compiler endpoint
421s, under shared CPU load; entry-proof performance remains a concrete follow-up.

Frontier: six controlled leaves and ten controlled parents. Whole-program coverage remains
**8/10**. Next is actual `cAddModN` with its substituted arguments, shifted entries and guard.
Full saved Shor/three-audit target specifications and whole-program error budgets remain open.
No `.qppm`, verify marker, algorithm proof or commit changed.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-ctrlcompare-20260915/evidence/`.
Handoff section 25 records exact scope, measurements, next integration steps and a logging
mistake: the initial wrapper overwrote the previous milestone's raw build log. Its historical
validation hashes were preserved; all previous exports were replayed in this new final audit.
Use this session's final log and validation report for current reproducible evidence.

### 2026-09-15: reusable masked preparation and actual modular-adder first child

`ShorMasked*Family` provides masked preparation at symbolic site/record entries with an
incoming record map, loaded value, explicit control role and checked recursion capacities.
It proves the actual emitted-body substitution and binder hygiene. The existing controlled
comparison suffix now uses this family with its original statement and assumptions; the full
comparison endpoint was rebuilt successfully.

`ShorModAdd.compiler_correct` closes the actual first condAdd child of controlled cAddModN,
with ctrl substituted for formal flag and source/target fuels 28/138. All three stage
admissions and both record boundaries are discharged. Actual source and target caller-head
pins check the zero-test, empty then branch and the first call in the else branch.
Admission includes D + 248*bits <= R and R + 744*bits <= M with the stated wire separation.
The zero local compiler error is retained inside the full quantitative correctness relation.

| check | result |
|---|---|
| `ShorModAddFirstContracts` | **4,230 jobs, 0 errors** |
| `shor-modadd-first-contracts` | **538 exports, none missing or rejected** |
| provenance | **3,191 manifest inputs; 906 target inputs; no target/private mismatches** |
| sampled worker peak | **initial below 3.7 GiB; final below 3.2 GiB; no watchdog stops** |
| ten new Lean files and revised suffix | **all lines under 100 characters; no proof escapes** |

Three unrelated main-tree changes outside the target closure were preserved and recorded in
the validation report. Two redundant omega steps trigger harmless linter warnings. No `.qppm`,
verify marker, source algorithm proof or commit changed.

Whole-program coverage remains **8/10**; six controlled leaves and ten controlled parent names.
This is a caller-specific instance, not a full cAddModN endpoint or a new parent-name count.
Its shifted compareConst/condSub/ctrlCompare children, final copy and guard still need assembly.
The complete saved Shor/three-audit target specs and whole-program error budgets remain open.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-prep-family-20260915/evidence/`.
Handoff section 26 records the checked scope, measurements and three syntax traps: actual
emitted loop indices, capture-avoiding substitution metadata, and the caller's branch polarity
and target grouping. Failed attempts were rejected; the final aggregate and audit passed.

### 2026-09-15: complete controlled modular-adder compiler endpoint

ShorModular.compiler_correct closes the actual retained !ctl!cAddModN call at source/target
fuels 31/142. All four children use their actual preceding allocation/record entries, followed
by the emitted final CCX and the actual zero-test guard. Complete source/target body pins,
all child-position pins, generated admissions and shared record boundaries are accepted.

The explicit admission includes D + 956*bits + 63 <= R, R + 2868*bits + 189 <= M and
M < dim, with the stated wire bounds and separation. Zero local compiler error is proved
inside the full quantitative relation; source and whole-program approximation are not erased.

Reusable additions are the constant-preparation family, explicit-entry packet-call adapter,
checked skip adapter and five-stage sequence grouping. Independent boundary/admission lemmas
resolved a combined proof's heartbeat limit while preserving the public statement. Testing
also caught an omitted retained condAdd inside condSub; both call levels are now checked.

| check | result |
|---|---|
| ShorModularContracts | **4,260 jobs, 0 errors** |
| shor-modular-contracts | **651 exports, none missing or rejected** |
| provenance | **983 manifest inputs; 936 target inputs; no mismatches or missing inputs** |
| final sampled worker peak | **4.950 GiB; no watchdog stops** |
| 30 new Lean files | **all lines under 100 characters; no proof escapes** |

The 651-export aggregate adds 113 exports to the prior 538. Target inputs increased by 30;
the smaller overall manifest excludes archived historical cache extras, using the unchanged
snapshot helper and complete independent closure validation. Handoff section 27 explains this.

The frontier is six controlled leaves and **eleven controlled parent names**. Whole-program
coverage remains **8/10**. Full saved Shor and three-audit target specs and total approximation
budgets remain open. Next are actual-operand/entry/offset specialization, modMulConst,
modMulInPlace and shifted modMulMCP. This root-zero formal-argument endpoint is not those
caller instances or the full saved .qppm correctness statement.

Evidence: C:/Users/yezhu/.codex/scratch/FormalRV-shor-modadd-compare-20260915/evidence/.
The final build log, source manifest and ShorModularContracts.validation.json agree. No .qppm,
verify marker, source algorithm proof or commit changed. No build from this session remains
running. Handoff section 27 preserves the failed attempts, exact scope and performance limits.


### 2026-09-15: packet-backed production provider bridge

ShorPacketProviderContracts builds with **4,267 jobs, 0 errors**; validator
shor-packet-provider-contracts accepts **696 exports** (45 additional), with 990 manifest
inputs and 943 target inputs. No rejected/missing exports or source/provenance mismatches.
Seven new Lean files; no proof escapes; all lines below 100 characters.

Packet-backed callees now have a production frontend, checked loop/placement adapters and
an exact-instance catalog. Native compatibility preserves conditions and full quantitative
bounds. The frontend selects Shor's completed formal-argument modular-adder certificate.
Empty catalogs and incompatible fuels, entries, record maps and offsets refuse calls.
Actual modMulConst operands are pinned and are proved NOT covered by that root registration.

The next shifted caller uses a copied local control at 3*bits+3 and local scratch at 3*bits+4,
with outer CX copies surrounding the shift(bits) call. Source shape and target embedded-call
pins pass. These are syntax and provider checks, not a multiplication compiler endpoint.

Coverage remains **8/10**. Actual multiplication-loop callee specialization, complete saved
Shor .qppm correctness and total approximation budgets remain open. No saved artifact,
source algorithm proof or commit changed. See handoff §28 and evidence under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-packet-provider-20260915/evidence/.


### 2026-09-15: symbolic masked-preparation specialization

ShorMaskedInstanceContracts: **4,277 jobs, 0 errors**; independent validator accepts
**730 exports** (34 additional), with 1,000 manifest inputs and 953 target inputs.
No missing/rejected exports or source/provenance mismatches. Nine new Lean files have
all lines below 100 characters and no proof escapes.

The masked-preparation leaf now accepts symbolic operands and live data offset, site/record
entries and incoming record map. Its exact source/target body pins, allocation layout and
packet-provider selection are proved. The concrete multiplication-operand instance discharges
all generated conditions and proves zero local compiler error, preserving full packet bounds.
The existing symbolic CCX normal form is reused; allocation retargeting transports proof only.

This closes one leaf instance, not the complete multiplication callee or loop. Coverage remains
**8/10**. Remaining child specializations, multiplication assembly, saved Shor .qppm correctness,
total approximation budgets and three-audit saved target specs remain open. No saved artifact,
source algorithm proof or commit changed. See handoff section 29 and evidence under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-masked-instance-20260915/evidence/.


### 2026-09-15: multiplication constant/carry instances and retained adder

ShorMultiplicationLeavesContracts: **4,289 jobs, 0 errors**. Independent validator accepts
**783 exports** (53 additional), with 1,012 manifest inputs and 965 target inputs. No missing
or rejected exports, unresolved paths, missing target inputs or source mismatches. Twelve new
Lean files have all lines under 100 characters and no proof escapes; final peak 3.039 GiB.

The constant-preparation family now supports symbolic operands, offset, allocation entries
and incoming map. Both actual multiplication-comparison positions pass their full generated
conditions and frontend selections. All three base-2 carry cells and their forward/reverse
loop layouts are checked. The retained base-2 adder composes the actual majority/unmajority
exit state and discharges all conditions, using 206 sites and 618 records per bit.

The adder wrapper uses symbolic named offset/site/record entries. It is not yet registered
at the preceding preparation's expression indices; numeric environment substitution alone
cannot establish that match. The generic carry loop constructors support arbitrary entry
expressions for the next assembly step. No whole multiplication endpoint is claimed.

Coverage remains **8/10**. Exact-entry conditional/modular assembly, the full multiplication
loop, saved Shor .qppm correctness, total approximation budgets and three-audit target specs
remain open. No .qppm, source algorithm proof or commit changed. See handoff section 30 and
C:/Users/yezhu/.codex/scratch/FormalRV-shor-constant-instance-20260915/evidence/.


### 2026-09-15: actual multiplication conditional-addition call

ShorMultiplicationCondAddContracts: **4,296 jobs, 0 errors**. Independent validator accepts
**810 exports** (27 additional), with 1,019 manifest inputs and 972 target inputs. No missing
or rejected exports, unresolved paths, missing inputs or source mismatches. Seven new Lean
files have all lines under 100 characters and no proof escapes; final sampled peak 3.559 GiB.

The actual prepMasked/adder/prepMasked sequence is assembled with exact preceding scope,
record and map expressions. Every generated condition and shared boundary is proved, and the
retained condAdd parent at 28/138 is selected by the production frontend. Exact exit summaries
give 248 sites and 744 records per bit and preserve the incoming name map. Packet entry
transport is reusable and preserves all admission conditions and quantitative bounds.

External entry expressions are still named site/record/offset variables; this certificate
is not yet the outer multiplication-loop instance or full cAddModN. Next are the exact-entry
constant comparison, subtraction and controlled comparison stages, then modular/loop assembly.
Coverage remains **8/10**. Saved Shor .qppm correctness, total approximation budgets and all
three audited saved-target specs remain open. No .qppm, source algorithm proof or commit
changed. See handoff section 31 and evidence under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-condadd-20260915/evidence/.


### 2026-09-15: multiplication comparison core; aggregate validation pending

The actual constant-comparison stages, physical admissions, assembled retained parent,
local-error theorem, shared boundaries and numeric resource summaries passed in comparison-2.
The output map is proved to add 42 bindings and retain the input as a list tail. An earlier
unchanged-map claim was false and corrected; the packet construction already threaded the
actual map. No required admission or bound was weakened.

The provider check was manually stopped after 829 seconds. A local opacity change is under
test in comparison-3, which also rebuilds changed shared dependencies (4,405-job graph).
There is no accepted aggregate or independent export total for this milestone yet.
Coverage remains 8/10; saved Shor correctness and total approximation remain open.
See handoff section 32 and evidence under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-compare-20260915/evidence/.


### 2026-09-15: explicit catalog selection; subtraction verification in progress

CitedPinnedCatalog's four general exports pass the isolated Lean/axiom check. The concrete
comparison provider now passes all five exports in 89.15 seconds; its aggregate import passes
too. These are diagnostic checks using copied cached dependencies, not final source-matched
aggregate acceptance. The previous approach remained unfinished when stopped at 829 seconds.

The actual multiplication subtraction retains both condSub and nested condAdd. Preparation,
carry stages, assembled calls and prefix/middle physical admissions pass diagnostic checks.
Cleanup admission, combined conditions, resources and provider remain under test. The final
ShorMultiplicationSubtractContracts build is running against a 1,045-input snapshot. Expected
exports: 847 for comparison, 877 with subtraction; neither is an accepted total yet.

Coverage remains 8/10. Saved Shor correctness and total approximation remain open. No saved
.qppm or source algorithm proof changed. See handoff section 33, diagnostic evidence under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-diagnostic-20260915/ and final-build evidence
under C:/Users/yezhu/.codex/scratch/FormalRV-shor-multiplication-subtract-20260915/.


### 2026-09-15: actual subtraction diagnostic complete; modular assembly queued

All 13 isolated diagnostic modules passed: generic pinned selection, comparison provider
and aggregate, and all ten actual-subtraction modules. The logs contain 39 accepted export
lines and no rejected exports. This uses copied cached dependencies; the source-matched
ShorMultiplicationSubtractContracts build is still running and is not accepted yet.

Controlled comparison at actual multiplication operands has passed Stages, Tail and
PrefixAdmission; subsequent diagnostic checks are running. The complete guarded modular
addition is drafted in six ShorMulModular files and queued after those checks. No new
whole-program coverage is claimed. Handoff sections 33-34 and diagnostic resume.json
identify the exact scope, pending checks, logs and next steps.

The controlled-comparison assembly subsequently passed in 540.82 seconds after all three
stage-admission modules passed. Record/resource/provider checks remain pending.

CitedContractiveForward adds a generic forward-run packet using the approximation lane's
proved PrimitiveRunPacket.produce. Its three exports passed direct Lean in 24.66 seconds;
conditions and allocation metadata are preserved, and all amplification bounds are one.
Its adoption at the new final flag copy is undergoing a concrete check. This does not
prove unit amplification for the complete prefix; existing forward comparison copies
still need that integration. The separate approximation handoff records the already-proved
QFT error and synthEps budget. Whole-program composition and saved target transport remain open.


### 2026-09-16: actual guarded modular addition passes diagnostics

All 17 new modules passed, with 63 accepted export checks and no tested-source mismatches.
This includes complete controlled comparison (36), actual guarded modular addition (24),
and generic forward unit-amplification packets (3). The guarded call restores the incoming
name map and advances sites by 956*bits+63 and records by 2868*bits+189. Production selection
and all admissions passed. This is not yet the outer multiplication loop or full saved Shor.

Reusing resource summaries shortened the final-copy check from 661.16 to 46.45 seconds,
without changing its statement or bounds. Handoff section 34 consolidates evidence and traps.

The full aggregate now targets ShorMulModularContracts in the modular-20260916 evidence
directory. Snapshot: 1062 files, 1023 modules, all 24 reader stamps reused. The earlier
subtraction build was deliberately stopped to extend this target; its completed dependency
work is retained, but neither aggregate is accepted yet. Expected full export count: 940.
The full build and independent provenance validator must pass before reporting acceptance.

### 2026-09-16: actual modular-addition aggregate accepted

ShorMulModularContracts completed 4,433 jobs; the independent milestone validator accepted
all 940 cumulative export gates, with zero missing/rejected exports. All 1,015 target inputs
match the build snapshot. Peak sampled worker memory was 5.327 GiB, without watchdog stops.
The separate broad snapshot check found two changed main-checkout .prog files outside this
target's closure (CainXu2026 and Gidney2025); that broad check did not pass. The original
reports are preserved in the modular-20260916 evidence directory. Handoff section 35 records
the distinction. Whole-program coverage remains 8/10; saved Shor correctness remains open.

### 2026-09-16: unconditional preparation and carry layouts accepted

ShorMultiplicationLayoutContracts passed 4,438 jobs and all 964 cumulative export gates.
Its 24 new checks cover masked/constant preparation scope and allocation summaries, actual
masked-preparation packets at arbitrary expression entries, and both carry-loop directions.
Masked and carry scope/cursor exits are proved equal to the existing packets' exits.
The summaries are unconditional syntax evidence, independent of physical admission.

Milestone validation and the broad snapshot check both passed: 1,067 manifest inputs,
1,020 target inputs, no mismatches, missing exports, rejected exports or unresolved paths.
Evidence: C:/Users/yezhu/.codex/scratch/FormalRV-shor-loop-summaries-20260916/evidence/.
The accepted log is layout-3.build.log. Handoff section 36 records exact scope and next steps.
This closes leaf layout prerequisites, not the parent multiplication loop or saved Shor proof.

### 2026-09-16: arbitrary-entry carry chains and adder accepted

ShorMultiplicationChainContracts passed 4,444 jobs and all 995 cumulative export gates
(31 new). The majority and unmajority calls and their parent adder now accept arbitrary
site/record/offset expressions. Checked body substitution excludes binder capture; exact
scope/allocation exits compose alongside the packets, and production frontend selection is
proved at the same symbolic entry. Full generated conditions and bounds remain intact.

Milestone validation and broad snapshot verification passed with zero mismatches across
1,073 manifest inputs, including 1,026 target inputs. Evidence is under
C:/Users/yezhu/.codex/scratch/FormalRV-shor-chain-entry-20260916/evidence/;
the accepted log is chain-5.build.log. Handoff section 37 records the adapter representation
trap and next composition steps. Whole-program coverage remains 8/10, and the outer
multiplication loop and saved Shor correctness remain open.

### 2026-09-16: arbitrary-entry conditional addition and full bounds accepted

ShorMultiplicationCondAddEntryContracts passed 4,452 jobs and all 1,050 cumulative export
gates, with no missing/rejected exports. Milestone and broad snapshot validation found zero
mismatches across 1,081 inputs, including 1,034 target dependencies.

Conditional addition now composes the actual preparation/adder/preparation calls at arbitrary
symbolic entries, with derived binder hygiene, independent layout summaries, exact packet-exit
agreement and production frontend selection. Full Bounds.exact identities cover the new chain,
adder and conditional-addition packets, reusing the accepted approximation infrastructure.
All physical conditions are retained. There are 33 newly written checks and 22 reused
quantitative checks newly included in this cumulative milestone.

Evidence: C:/Users/yezhu/.codex/scratch/FormalRV-shor-condadd-entry-20260916/evidence/.
The final log is condadd-3.build.log. Handoff section 38 records scope and next steps.
Comparison/subtraction composition, the outer multiplication loop and saved Shor proof remain
open; whole-program coverage stays 8/10.

### 2026-09-16: arbitrary-entry comparison accepted

ShorMultiplicationCompareEntryContracts passed 4,461 jobs and all 1,111 cumulative export
gates (61 new). The actual five-child comparison has arbitrary-entry packets, unconditional
layout summaries, exact packet-exit agreement, full unit bounds and frontend selection.
It is also instantiated at the preceding conditional addition's exact exit. The exposed copy
adds 42 record bindings, whose actual map is retained through the remaining children.

All 1,043 target inputs match; milestone validation passed. Broad snapshot verification found
one unrelated main-checkout change in Gidney2025/Gidney2025.prog and did not pass. Reports
are preserved under C:/Users/yezhu/.codex/scratch/FormalRV-shor-compare-entry-20260916/evidence/;
the accepted final log is compare-5.build.log. Handoff section 39 records scope and next steps.
Subtraction and controlled-comparison entry composition, the outer loop and saved Shor proof
remain open. Whole-program coverage stays 8/10.


### 2026-09-16: arbitrary-entry guarded modular addition accepted

ShorMulModularEntryContracts passed 4,479 jobs and all
1,238 cumulative export gates (127 newly written since the comparison
milestone). Subtraction, controlled comparison and the final copy now compose into the actual
guarded modular-addition call at arbitrary symbolic entries. Both nested subtraction calls
remain retained. Every child consumes the prior record map, including exposed-copy bindings;
the guard's restoration of the incoming map is proved. Full unit bounds, production frontend
selection, unconditional layout summaries and exact packet-exit agreement pass.

Milestone validation found 0 source mismatches across
1,108 manifest inputs, including 1,061 target dependencies.
Evidence: C:/Users/yezhu/.codex/scratch/FormalRV-shor-subtract-entry-20260916/evidence-modular/;
accepted log modular-3.build.log. Handoff section 41 records construction and build provenance.
Physical conditions, the outer w-loop, shifted MCP and saved whole-program Shor correctness
remain open. Whole-program coverage stays 8/10.

### 2026-09-16: joint compiler certificates and recursive callee construction accepted

`CertifiedFrontendContracts` passed 4,158 jobs and all 72 required exports, with no source mismatches or rejected exports. One certificate now carries the semantic packet and its unconditional scoping/allocation equations. Structural composition derives both together; ascending and H-associated loop layouts are inferred from body certificates.

`CertifiedRecursiveFrontend` checks supported uncached callee bodies recursively and reuses typed supplied certificates. The compiler endpoint transfers exact or approximate source specifications while retaining compiler error and source-error amplification. Tests cover old/new loop conditions, missing callees at zero iterations, two nested calls with positive error addition, and an admitted non-Clifford run with proved unit bounds. No algorithm proof was repeated. This is soundness of successful certified generation, not completeness for all raw compiler outputs.

Evidence: C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence-frontend/CertifiedFrontendContracts.validation.json. Accepted log `frontend-contracts-8.build.log`; peak worker 2,545,872,896 bytes, no memory stops.

Production modular-addition/copy migration is written but its aggregate rebuild is pending. No legacy deletion is counted yet. The broader proof migration and saved whole-program Shor correctness remain open; whole-program coverage stays 8/10.


2026-09-16 certificate fuel reuse: 24 clean exports passed direct combined kernel checking
(`fuel-catalog-diagnostic-4.log`, peak 2344865792 bytes). Conditions and positive phase error
are preserved when increasing fuels 3/2 to 9/8; the typed cache refuses insufficient fuel.
Normal `CertifiedFuelContracts` aggregate validation is pending. Production refactor attempt
`contracts-4.build.log` was stopped at 4369/4496 after detecting another session's parser
change; its frozen snapshot is not current-source acceptance. Restarted current-source
framework build in `fuel-contracts-1.build.log`. No legacy deletion; coverage remains 8/10.


2026-09-16 framework snapshot result: fuel-contracts-1 passes 4162 jobs and all 96 required
exports (peak 2566737920 bytes, no memory stops), but current-source validation is false:
QParamSpec/Parser.lean changed concurrently. Frozen evidence: evidence-fuel-1/. Do not count
this as source-matched acceptance. CertifiedContext passed five direct exports; its shared
transport refactor and the Shor dynamic-entry/fuel provider await aggregate validation.
No legacy deletion or whole-Shor coverage increment; coverage stays 8/10.


### 2026-09-17: certified compiler production refactor and deletion accepted

`CertifiedCompilerContracts` passed **4501 jobs and all 1346 required exports** after cleanup.
Validation reports zero missing/rejected exports, zero unresolved/unrecorded target inputs and
zero source mismatches. Peak worker memory: 3461533696 bytes; no memory stops.

The shared exact/approximate source-spec transport now serves checked, backward and certified
compiler interfaces. Three copy entries and the modular-addition entry/family use joint
semantic/layout certificates. The obsolete `ShorMulModularEntrySummaries.lean` and its sole
import are deleted; the post-deletion build passed. Five resource theorem statements are
unchanged while their implementation reuses callee summaries; that module's observed build
time fell from 1124 seconds to 70 seconds.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-certified-compiler-refactor-20260916/evidence-post-cleanup-8/`;
log `contracts-8.build.log`, report `CertifiedCompilerContracts.validation.json`.
Handoff section 45 records exact scope and evidence classification. The broader proof migration
and saved whole-program Shor correctness remain open. **Coverage remains 8/10.**


### 2026-09-17: actual outer multiplication loop producer accepted

The new interface now generates the certificate and both layout summaries for the actual
`!ctl!modMulConst` loop using the modular-addition family provider. Its compiler connection
uses the shared theorem in two proof lines. `ShorMultiplicationCertifiedLoop` preserves the
actual target call and the generated error bound; physical admission remains explicit.

The extended `CertifiedCompilerContracts` aggregate passed **4502 jobs / 1355 required
exports**, none missing or rejected, with zero source mismatches. New module build: 98 seconds;
peak worker: 5848965120 bytes; no memory stops. Evidence: scratch
`FormalRV-certified-compiler-refactor-20260916/evidence/`, `contracts-9.build.log` and
`CertifiedCompilerContracts.validation.json`. Handoff section 46 states the exact boundary.
Whole-program Shor correctness and the broader proof migration remain open. **Coverage: 8/10.**


### 2026-09-17: evaluated-entry transport and multiplication-loop resource view

`CertifiedCompilerContracts`: **4504 jobs, 1368 required exports, zero missing/rejected exports
and zero source mismatches**. Evidence: `FormalRV-certified-compiler-refactor-20260916/evidence/`,
`contracts-11.build.log`, `CertifiedCompilerContracts.validation.json`; handoff section 47.

The actual generated outer multiplication loop has a proved zero compiler-error contribution
and record interval `[R, R + (2868 * bits + 189) * bits)`. The explicit capacity bound discharges
its outer record-interval constraint. Generic evaluated-entry transport covers run/skip admission
and Rz/controlled-Rz admission with complete bounds preserved; the actual final CCX copy uses it.
Thirteen new exports relative to section 46. Full physical admission and the whole-Shor saved
`.qppm` theorem remain open; **coverage stays 8/10**. Source approximation is never discarded.


### 2026-09-17: whole source/control bridge and source-column transfer checked locally

The actual shProgCtrlFree program under shGadgetsCtl now has a checked bridge to the original
Shor source command on its specified input. Parsed MCP control elimination, copied controls,
symbolic loop iteration and Hadamard preparation compose without re-proving the algorithm.
ShorControlColumns.columns transports BOTH original parsed source columns, retaining the
compiler's borrowed-wire fit obligation. Scratch checks all exit 0, standard axioms only;
whole-program bridge peak 2,373,591,040 bytes, column-transfer peak 2,375,426,048 bytes.
Evidence: shor-control-program-1.log and shor-control-columns-1.log in the current scratch
folder's evidence directory. Handoff sections 52–53 give the component evidence.

Main import splits and aggregate registration are still pending while contracts12 builds.
The saved .qppm correctness theorem does not yet exist; target admission and composition
remain open. Whole-program target coverage stays 8/10.


Shor source-control follow-up: 15 main modules compile separately (99 clean gates);
the 591-input reachable closure matches the split-check snapshot. Budget-context source
columns and saved transport side conditions also compile separately (5 + 6 clean gates).
The target multiplication admission and final .qppm theorem remain open. Coverage: 8/10.

Saved-outcome transport inputs: six further clean gates, exit 0; actual classical record
reads require rec+2*m <= D. Candidate compiler rendering has two checked syntax pins and
preserves all spec blocks. Main saved .qppm is unchanged; whole execution proof stays open.
contracts12 was stopped incomplete; contracts11 remains the last aggregate acceptance.

Loop placement formulas: main-module split checks pass for concrete views (3 gates),
record boundaries (3), generic strides (2), and entry formulas (3). Full physical admission
and the saved whole-Shor theorem remain open; coverage stays 8/10. See handoff sections 58–59.


Focused Shor follow-up (2026-09-17): `ShorMultiplicationCarryScalars` (7 gates) and
`ShorMultiplicationCarryTransport` (2 gates) pass whole-file checks under their repository
module names. They prove carry allocation strides and inner-entry formulas, and
physical-check equality under the generated versus previous multiplication environments.
Evidence: scratch `evidence/loop-formulas-main-checks.json` (11 modules, 45 focused gates).
No new aggregate validation is claimed. The whole loop admission and saved `.qppm`
correctness theorem remain open; whole-program coverage stays 8/10.


### 2026-09-18: complete multiplication-body and physical-loop admission checked in scratch

All 113 captured body conditions now have full-file exit-zero proofs and clean axiom gates.
`ShorMultiplicationConcrete.body_admission` assembles them without additional premises;
`ShorMultiplicationCertifiedLoop.physical_admission` derives the generated zero-entry loop's
conditions from explicit capacity and wire-separation bounds. Both full-file checks and clean
gates passed. Evidence: `shor-body-admission-assembled-1.log` (peak 2,569,039,872 bytes) and
`shor-physical-admission-1.log` (peak 2,467,467,264 bytes), in the current scratch evidence folder.
The complete condition index and bank evidence are recorded in handoff section 71.

This is a local scratch milestone. Shifted/argument-instantiated enclosing calls, saved target
normalization, final approximate `.qppm` proof, publication and source-matched aggregate
validation remain open. The saved artifact is unchanged. **Whole-program coverage stays 8/10.**


### 2026-09-18: in-place multiplication and shifted carry-call admission

Scratch `ShorInPlacePhysicalAdmission.physical_admission` passes its full-file check and
clean gate. It assembles all three in-place stages, including 101 discharged inverse-body
conditions, under concrete capacity and separation bounds. Its named-argument instance does
not yet cover the shifted MCP call.

The three actual shifted carry-chain calls now have full-file checked physical admission at
arbitrary offset/site/record expressions: `!ctl!umaChainRev`, `!ctl!majChainInv`, and
`!ctl!majChain`. Source and target call-body pins are proved with explicit binder hygiene.
`ShorShiftedDescendingClosed` and `ShorShiftedMajorityClosed` each pass four clean gates;
their dependency closure has been copied into the repository with aggregate
`ShorShiftedCarryContracts`. Fresh aggregate/source-match validation is still pending.
Evidence indices in the current refactor scratch: `in-place-physical-checkpoint-20260918.json`,
`shifted-carry-checkpoint-20260918.json`, `shifted-all-carry-checkpoint-20260918.json`.

Typed carry reuse reduces the successful shifted modular-addition construction's peak from
8,211,705,856 to 4,843,356,160 bytes. Its physical admission is not yet proved. The enclosing
multipliers/MCP, saved normalization and approximate whole-program `.qppm` theorem remain
open. No saved artifact change. **Whole-program coverage stays 8/10.**

The shifted-carry publication now passes fresh aggregate validation:4,313 jobs,exit0,
36 new clean exports and895 source-matched target inputs,none missing or rejected.
Report: `shifted-carry-source-validation/ShorShiftedCarryContracts.validation.json` in the
current refactor scratch. This closes carry integration only; whole-program coverage8/10
and Shor's saved approximate target obligation remain unchanged.


### Shor shifted arithmetic checkpoint, 2026-09-18

Scratch-local contracts now checked for shifted masked preparation, constant preparation,
conditional addition, constant comparison, flag-controlled addition/subtraction, controlled
comparison, and the final controlled copy. Each accepted call is pinned to actual compiler
source/target bodies; admission, allocation outputs and compiler-error facts reuse the
compiler/callee theory. Comparison's first attempted wrapper was rejected because it used
value rather than 2^bits-value; the corrected wrapper passed. No quantum algorithm was reproved.

Evidence indices in the certified-compiler-refactor scratch workspace's evidence directory:
shifted-conditional-addition-checkpoint-20260918.json (42 gates),
shifted-comparison-components-checkpoint-20260918.json (32 gates),
shifted-comparison-local-closure-checkpoint-20260918.json (56 gates), and
shifted-modular-children-local-checkpoint-20260918.json (25 gates).
These are separate, disjoint source/log-hash checkpoints, not whole-program export coverage.
Modular parent composition is still being checked. Main saved .qppm unchanged; whole Shor
remains OPEN and the ledger stays8/10. Approximate source error and truncate budget still
must appear in the eventual complete target obligation.


### Shifted modular-adder contract checkpoint (2026-09-18)

Shor remains **8/10, OPEN**; saved `.qppm` unchanged. The actual shifted
`!ctl!cAddModN` callee now has a complete local compilation/admission/output contract:
source fuel37, target fuel146, 956*bits+63 sites, 2868*bits+189 records, binder freshness,
intervals and zero added arithmetic error. This does not remove source approximation.
Eight local module checks add33 disjoint gates, recorded with hashes in scratch
`evidence/shifted-modular-local-closure-checkpoint-20260918.json`.
Seventy dependency modules plus `ShorShiftedModularContracts` have been copied into the
repository with full imports; aggregate build and source/export validation are pending.
The multiplier, in-place/MCP composition and saved-target normalization/spec remain open.


**Shifted modular-adder repository validation (2026-09-18): PASSED.**
`ShorShiftedModularContracts`:4484 jobs,exit0,233 expected exports across70 new modules,
none missing/rejected;1066 target inputs unchanged. Evidence in scratch
`shifted-modular-source-validation/ShorShiftedModularContracts.validation.json`.
The unrelated main FormalRV.lean mismatch is retained and outside the target closure.
This supersedes the pending aggregate status above. Whole Shor stays8/10,OPEN; target
.qppm unchanged. Multiplication-loop construction/admission are the next active step.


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
