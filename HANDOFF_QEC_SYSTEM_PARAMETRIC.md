# HANDOFF — Parametric, printable surface-code (QEC) and System lowering

**You are picking up a finished phase and starting the next one.** Everything below was verified
against Lean source (file:line given) by a five-reader study plus an adversarial critic that re-read
the source itself. **§1 corrects an earlier draft of this document that was wrong** — that correction
is the single most important thing here, so read §1 before anything else.

**Do not trust this document. Re-verify §0.1 first (15 minutes).** This repo's two signature failures
are (a) re-deriving what already exists and (b) proving things about a look-alike object. Both are
easy to commit here.

---

## §0. ORIENTATION

### 0.1 START HERE — re-verify these five facts before planning anything

Run these. If any answer differs from what is claimed, **stop and report** — the plan changes.

```bash
cd <repo>

# (1) Is there exactly ONE PPMProg, and does Descent produce what QEC consumes?
grep -n "abbrev PPMProg\|inductive PPMStmt" FormalRV/PPM/Syntax/Program.lean
grep -n "def exactShorPPMFrame" FormalRV/Descent/FixedBridgeProof.lean
grep -n "def compileToPhysical" -A 3 FormalRV/QEC/Gidney21/Compiler/Lower.lean
#   EXPECT: PPMProg := List PPMStmt (:111), 8 ctors (:66); both sides name the SAME type.

# (2) ★ Is the PPM->physical map program-blind?  (THE blocking defect)
sed -n '44,66p' FormalRV/QEC/LogicalLayout/StimDriver.lean
#   EXPECT: compilePPM uses the statement ONLY via the Bool isPhysicalStmt, then appends the
#   identical `boardExtraction blocks 0 rounds`.  useT and measure => same circuit.

# (3) Do the magic-injection circuits exist, and are they really unwired?
grep -n "def useTCircuit\|def useCCZCircuit\|theorem useTCircuit_rounds" FormalRV/QEC/LogicalLayout/MagicMerge.lean
grep -rn "useTCircuit" --include=*.lean FormalRV/ | grep -v MagicMerge.lean | wc -l
#   EXPECT: definitions at :118/:139 with proofs at :125/:149, and ZERO call sites.

# (4) How disciplined is the layer you are entering?
grep -rc "^#verify_clean" FormalRV/QEC/ --include=*.lean | grep -v ":0" 
grep -rn "native_decide" --include=*.lean FormalRV/QEC/ | wc -l
#   EXPECT: 8 gates in ONE file (SmallCodeValidity.lean); ~231 native_decide.

# (5) Does a parametric RENDERER exist anywhere?
grep -rn "def render\|instance : ToString" --include=*.lean FormalRV/Descent/ | wc -l
grep -rn "PPMSym.render" --include=*.lean FormalRV/ | wc -l
#   EXPECT: 0 and 0.  (The string appears only in SHOR_PPM_PROGRAM.md:3 — see §4b.)
```

### 0.2 What is DONE — do not re-open, do not "improve"

`FormalRV/Descent/` — 76 modules, **2249 `#verify_clean` gates**, zero axioms beyond
`propext`/`Quot.sound`/`Classical.choice`, zero `sorry`.

```lean
FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc : FormalRV.PPM.Prog.PPMProg
```

| result | theorem |
|---|---|
| success probability from its **own Born weights** ≥ κ/(log₂N)⁴ | `FixedBridgeProof.frameSuccessProb_ge_kappa` |
| hypothesis-free at odd N=15 | `FixedBridgeProof.frameSuccessProb_at_15` |
| banded variant: proper band, positive bound, hypothesis-free, odd composite N=16385 | `BandedFrameRSA.bandedFrame_proper_positive_certificate_at_16385` |
| ε-parametric T-count, same object (Ross–Selinger = **named contract**) | `ResourceCapstone.synth_resource_capstone` |
| factoring ≡ order-finding under a good base | `FactoringBridge.frameFactorProb_eq_frameSuccessProb` |

**This phase consumes `exactShorPPMFrame`. It does not modify anything under `FormalRV/Descent/`.**

### 0.3 SCOPE — what this phase is and is NOT

**IS:** make the PPM→physical lowering depend on the program; give the QEC layer a parametric,
**printable** program form with an elaboration theorem; count resources without expansion; connect
`Descent` to `QEC`; reach the System layer under fixed device constraints.

**IS NOT:** re-verifying Descent. Retrofitting gates onto QEC's 1432 existing theorems (gate only
what you write or touch). Proving T-distillation, decoder correctness, per-request failure
probability, or physical error rates — those stay **named contracts** (§6). Building a fourth
`rep` algebra (§1a).

---

## §1. ★ THE GAP — CORRECTED AFTER STUDY. READ THIS TWICE.

An earlier draft of this document said *"QEC has no parametric syntax; build one."* **Wrong on both
halves.** Acting on it would have produced the repo's signature failure at industrial scale. This
section is why the plan looks the way it does.

### 1a. THREE parametric/`rep` algebras already exist. Do NOT add a fourth.

| algebra | where | has | lacks |
|---|---|---|---|
| `CycleSchedule` | `QEC/Time/LogicalCycle.lean:111` — `op / seq / par / rep (k : Nat)` | the only `rep` in `QEC/`; `duration (.rep k a) = k * duration a` | **no `expand`, no semantics** — cost/time algebra only |
| **`LaSre`** | `QEC/LatticeSurgery/LaSre.lean:35` — six **predicates** `Nat → Nat → Nat → Bool` | O(1) syntax at ANY width; kernel-clean ∀-width/∀-length engine (`kindChain_LaSCorrectFull`, `foldPPMProg_zMeas_scales` verified axiom-clean); no `native_decide` in tactic position under `LatticeSurgery/WidthScaling*` | **no lowering to a Clifford circuit** — `PhysOp`/`PhysCircuit` occur ZERO times under `QEC/LatticeSurgery/` |
| `CompressedSchedule` | `System/Artifacts/CompressedSchedule.lean` | symbolic acceptance + resource at n=1,000,000 in O(body); `symbolic_rep_implies_expanded_block_strict_ok` | lives at System, not QEC |
| `PhysCircuit` | `QEC/Circuit/PhysCircuit.lean:67`; `PhysOp` = 3 flat ctors `prep/cx/meas` | the Clifford reality | **no `rep`** |

The owner's ask — *"QEC layer where everything is concrete physical Clifford circuit, still
parametric"* — is exactly the missing **EDGE** between these, not a missing node.

### 1b. ★★★ THE BLOCKING DEFECT: the PPM→physical map does not depend on the program

`FormalRV/QEC/LogicalLayout/StimDriver.lean:60` —

```lean
def compilePPM (blocks : List CodeBlock) (rounds : Nat) : PPMProg → PhysCircuit
  | [] => []
  | st :: rest =>
      (if isPhysicalStmt st then boardExtraction blocks 0 rounds else [])
        ++ compilePPM blocks rounds rest
```

It destructures the statement **only** through the Bool `isPhysicalStmt` (:44). The Pauli product,
the qubit indices, the basis, and the `useT`-vs-`measure` distinction are **all discarded**.
**`useT q` and `measure c P` compile to literally the same `PhysCircuit`.**

`compilePPM` is an honest **cost skeleton** — its docstring is accurate about qubit count and
measurement totals — but it is **not a semantic lowering**, and **no function in this repo maps a
`PPMProg` to a physical circuit that depends on the program.**

⚠ Compressing that function with a `rep` constructor gives parametric syntax for a circuit that does
not depend on the program — failure (b) at industrial scale, exactly as `toEGate` sending
`.call`/`.H` to identity produced theorems about `skip`. Every resource theorem you then prove would
be TRUE and about nothing.

### 1c. ★★ `#verify_clean` CANNOT CATCH THIS

`scheduleFullyCorrect_of` and `progGadgets_each_verified` are argument-ignoring proofs that **pass the
gate**. Axiom-cleanliness is orthogonal to whether a theorem is *about* its subject. What catches it
is **attributable separating obligations and negative controls**, not gating.

Calibration: `FormalRV/QEC/` has **1432 theorems but only 8 `#verify_clean`, all in one file**, plus
**231 `native_decide`**. Descent has 2249 gates. **You are entering a far less disciplined layer than
the one you came from — and you cannot fix that by gating harder.**

---

## §2. WHAT ALREADY LINES UP (do not rebuild)

1. **The type match is real but semantically empty.** Exactly one `PPMProg`
   (`PPM/Syntax/Program.lean:111`, 8 ctors at :66). Descent produces it; `Lower.lean:33` consumes it.
   No fork, no adapter — but see §1b before celebrating.
2. **★ THE M1 FIX IS A WIRING JOB, NOT A BUILD JOB.** `QEC/LogicalLayout/MagicMerge.lean` already has
   `useTCircuit` (:118) and `useCCZCircuit` (:139) with proven theorems `useTCircuit_rounds` (:125)
   and `useCCZ_three_merges` (:149) — and **ZERO call sites** (verified twice).
3. **`Lower.lean` already separates spec from proof** ("definitions only, no proofs"). Extend it.
4. **`FormalRV/Contract/`** is the obligation⟂proof boundary: `Obligation.lean` has zero theorems and
   imports nothing from FormalRV; lemmas live in `Transfer.lean`; only `Contract/Instances/*` may
   name an IR. State QEC/System obligations as instances, not bespoke predicates.
5. **All 149 QEC modules are LIVE** (0 orphaned; repo-wide only 39 dead, all `Audit.Gidney2025.*`).
   **QEC→System is already wired** (6 files); only **Descent→QEC** is missing.
6. Existing pieces: `boardExtraction`; `uniformBoard surface27 n`
   (`LogicalLayout/PhysicalCompile.lean:355`); code families `Codes/*/{Surface,HGP,BB,LP}Family.lean`
   (total in `d`); resource counters `PPM/Resource/PPMResourceCount.lean` and
   `Resource/QECCircuitCount.lean` (with proven additivity).

---

## §3. KNOWN DEFECTS AND TRAPS

- **`d = 27` hardcoded** at `compileToPhysical` (`Lower.lean:33`); `compilePPM` takes `rounds` as a
  parameter, so only the entry point is specialised.
- **`surface27`'s `LogicalBasis` is the empty pair** `(fun _ => [], fun _ => [])`
  (`Compiler/Board.lean:17`) — **the board declares NO logical operators.** Any logical-correctness
  claim on this board needs that filled in first.
- **No `PPMProg → List CodeBlock` exists.** `gadgetBoard` is keyed on a `Gate` (`Board.lean:21`).
  Easy to build (`uniformBoard surface27 n`) but needs a `PPMProg`-level width function, absent in QEC.
- **Two different PPM types**: the real `PPMProg := List PPMStmt` vs `PPMProgram := List PPMCommand`
  (`PPM/Compiler/CircuitFragmentClassifierAndCompiler.lean:145`), whose correctness theorem is
  abstract and never instantiated. Do not conflate them.
- **Scale**: `famWidth 7 5 15 2 8` (~3600 wires) already stack-overflows *elaboration*. Any plan
  requiring a materialised flat circuit for Shor is dead on arrival.
- **`native_decide` is pervasive in QEC** (231). Repo rules ban it in real theorems. Check
  load-bearingness before trusting any QEC theorem that uses it; do not add more.

---

## §4. THE PLAN — dependencies, acceptance criteria, and the tell for each

Ranked by *what, if wrong, invalidates the most downstream work.* **M1 gates everything.**

```
M1 ──▶ M2 ──▶ M3 ──▶ M4 ──▶ M6 ──▶ M7
        │       │      │
        └──▶ R1─┴─R2──▶R3 ──▶ R4 ──▶ R5   (rendering track, §4b)
                              M5 (board) feeds M6
```

### M1 — MAKE PPM→PHYSICAL DEPEND ON THE STATEMENT
Rewrite `compilePPM` (`StimDriver.lean:60`) so `measure c P` dispatches through a surgery gadget on
the blocks `P` actually touches, and `useT` / `useCCZ` dispatch to the existing, proven, unwired
`MagicMerge.useTCircuit` / `useCCZCircuit`. Wire or delete `cyclePhysical` (`:39`, dead).

**DONE WHEN** — all three, in the same increment:
1. two programs differing only in one `measure`'s Pauli support compile to **different** circuits;
2. `useT q` compiles to something `measure c P` does not;
3. both are stated as theorems or `#guard`s **with the inequality explicit**, not as prose.

**THE TELL YOU HAVE NOT FIXED IT:** you cannot exhibit two programs with different circuits. If your
separating example needs `native_decide` to evaluate, you have not fixed it either — shrink the
example until it is `decide`-free or `rfl`.

**IF M1 IS IMPOSSIBLE** (e.g. the surgery gadgets cannot express what `measure` needs): stop, report
exactly which constructor cannot be lowered and why. Do not proceed to M2 — everything downstream
would be about `skip`.

### M2 — CHOOSE THE TARGET OBJECT (before writing one constructor)
Pick among §1a's three. A fourth is failure (a). Cheapest sound architecture the study identified:
give `CycleSchedule` the missing `expand : CycleSchedule → PhysCircuit` plus symbolic indexing, so
the `rep` algebra that exists acquires the Clifford semantics it lacks. Weigh against lowering
`LaSre` (only kernel-clean ∀-width engine, but no circuit).

**DONE WHEN** a written justification exists naming the chosen object, what it already gives you,
what you must add, and why the other two were rejected. **Write this before building.**

**THE TELL:** if your justification would read identically for all three candidates, you have not
actually chosen.

### M3 — THE ELABORATION THEOREM
*expand-agrees-with-ground*, in the shape of `Descent/Parametric.lean:293 toPPMSym_elab`. The in-repo
exemplar of the discipline is `Circ.toPPMSym` (`Parametric.lean:50`): *"structure-preserving, NO
evaluation."*

**DONE WHEN** there is a `#verify_clean` theorem saying the parametric route and the ground route
agree, quantified over the parameters — not checked at one instance.

**THE TELL:** if the theorem holds only at fixed numerals, you have a validation, not a bridge —
and you now own two unrelated objects.

### M4 — O(body) RESOURCE + INVARIANT CHECKING WITHOUT EXPANSION
Follow `System/Artifacts/CompressedRepeat/SymbolicRepeatSoundness.lean`: check the body once,
conclude for all n. Reuse the existing counters (§2.6); write no new ones.

**DONE WHEN** a resource/invariant result holds `∀ n` with cost independent of `n`, and you can state
the count at a large `n` without elaboration blowing up.

**THE TELL:** elaboration time grows with `n`.

### M5 — THE BOARD
`PPMProg → List CodeBlock` plus the coverage invariant (every qubit index the program touches has a
patch), stated as a `Contract` obligation. Fill `surface27`'s empty `LogicalBasis` if any
logical-correctness claim depends on it.

**DONE WHEN** the coverage invariant is a theorem, and there is a negative control: a program/board
pair that **fails** it, failing for the right reason.

### M6 — CONNECT DESCENT
First module importing `FormalRV.Descent` from the QEC side.

**DONE WHEN** a tiny concrete instance goes `PPMProg → parametric object → PhysCircuit` with a
resource count out, **as a theorem, not a `#eval`**, carrying M1's separating control.
Small and real beats large and asserted.

### M7 — SYSTEM WITH FIXED CONSTRAINTS
Vocabulary exists (`System/Params`, `Bounds`, `Invariants`, `Core/Architecture.lean`,
`scheduleWithinWallclock`). Instantiate; do not redesign.

**DONE WHEN** a device constraint (qubit capacity, factory count, decoder latency, wallclock) is
stated over the M6 object and either satisfied or explicitly reported as violated with the number.

---

## §4b. ★★★ HUMAN-READABLE RENDERING IS A FIRST-CLASS REQUIREMENT

**Owner, verbatim:** *"I not only want you to have an inherent syntax that Lean can read, but it
should also be able to be pretty printed (just as what already exists at PPM/Arithmetic layer) where
a human being can also read and check!!!! This is still printable as the program is parametric, and
basically you are just replacing the original PPM → actual logical operation + syndrome extraction
circuit, large but finite."*

Each PPM statement expands to a BOUNDED block (one logical operation plus its syndrome extraction),
loops stay loops, parameters stay parameters — so the printed QEC program is a few hundred lines
**regardless of N**. **Printability is the TEST of parametricity, not a by-product.** If you cannot
print it, it is not parametric; you have merely compressed something. This also constrains the
syntax: it forces **named loop variables and symbolic offsets**, not anonymous de Bruijn indices.

### ⚠ THE HONEST STATE — met at NO layer today

| what | exists? |
|---|---|
| `PPMStmt.render` / `PPMProg.render` (`PPM/Syntax/Notation.lean:121,140`) | ✅ but **FLAT** — explodes at scale |
| `Labeling.renderProg (blocks) (p : PPMProg)` (`QEC/LogicalLayout/Labeling.lean:210`) | ✅ flat, but **board-labelled** — best existing model for QEC legibility; reuse it |
| `PhysCircuit.toStim` (`QEC/Circuit/PhysCircuit.lean:309`) | ✅ flat, machine format, not for human checking |
| **renderer for any PARAMETRIC form** (`PPMSym`, `LaSre`, `CycleSchedule`) | ❌ **NONE — zero `render`/`ToString` in all of `FormalRV/Descent/`** |
| `GExpr` printer | ❌ only `deriving Repr` (`Shor/Program/GateLang.lean:52`) — gives `GExpr.add (var "j") (lit 1)`, not `j + 1` |

### ⚠⚠ A LIVE DRIFT RISK TO FIX OR FLAG
`FormalRV/Descent/SHOR_PPM_PROGRAM.md:3` claims *"Generated by `FormalRV.Descent.PPMSym.render`"*.
**That function does not exist** — the string occurs in the repo exactly once, in that sentence. The
document is hand-maintained while claiming machine provenance, so it can go silently false. Use it as
the **spec for what good output looks like** (loops as loops, `bits`/`N`/`a`/`ainv` as parameters);
do not treat it as evidence the renderer exists.

### DELIVERABLES
- **R1 — `GExpr` pretty-printer.** Infix, precedence-aware: `j + 1`, `2^k`, `P[j]`. Everything else
  depends on it. Small, self-contained, do it first.
- **R2 — Parametric PPM renderer (`PPMSym.render`).** Makes `SHOR_PPM_PROGRAM.md` machine-generated
  and retires the drift risk. Reuse `PPMStmt.render` for leaves.
- **R3 — Parametric QEC renderer** on the M2 object, showing per PPM statement the *logical
  operation* and its *syndrome extraction*, with board labels — reuse `Labeling.renderProg` /
  `renderAddr` / `renderProduct`, which already know how to name patches.
- **R4 — ★ ANTI-DRIFT DISCIPLINE (do not skip).** For each renderer, in the SAME increment, a
  `#guard` at small concrete parameters: *rendering the PARAMETRIC program at instantiated parameters
  equals rendering the GROUND program the ground compiler produces.* This is the printing analogue of
  `toPPMSym_elab`. Pair it with a NEGATIVE control — perturb one parameter, confirm the output
  **changes** — so the guard cannot pass vacuously.
- **R5 — Print the QEC lowering at small parameters and READ IT.** Human inspection is the acceptance
  test for this layer, and the cheapest detector for §1b: **if `useT` and `measure` print identically,
  the lowering is still blind.**

---

## §5. HOUSE RULES (violating these makes the work worthless)

1. **Parametric at every layer.** A flat list of a million ops is a failed design, not a big success.
2. **Printable.** See §4b. Printability is the test, not the garnish.
3. **Spec ⟂ proof.** Syntax and compiler modules contain **definitions only**; theorems live in
   sibling `Resource.lean` / `Correctness.lean`. `Lower.lean` and `Contract/Obligation.lean` are the
   in-repo exemplars.
4. **Survey before writing.** 2249 gated theorems in Descent alone. Re-deriving one is a defect.
   Grep first; report what you reused.
5. No `by decide` in any theorem that binds a parameter. No `sorry` / `axiom` / `native_decide` /
   `admit` **in anything you write**. A `#guard` is an untrusted interpreter result and never stands
   in for a proof.
6. Every theorem you write carries `#verify_clean`, ACCEPTing with axioms exactly
   `[propext, Quot.sound, Classical.choice]` — **but see §1c: the gate cannot tell you a theorem is
   about its subject.** Pair it with separating obligations.
7. `export LEAN_NUM_THREADS=2`; **never run two `lake build`s concurrently** (OOM, ~11GB/file).
   Prefer the lean-lsp MCP tools (`lean_diagnostic_messages`, `lean_goal`, `lean_multi_attempt`) —
   far faster than rebuilding.
8. **Negative controls must be attributable.** A guard that restates its input certifies the defect
   it was written to catch — that has happened three times in this repo.
9. Do not edit `FormalRV/Descent/`. Do not retrofit gates onto QEC's existing 1432 theorems.

---

## §6. WHAT MUST STAY A NAMED CONTRACT (do not claim these)

T-state distillation cost; per-request failure probability; decoder correctness; physical error
rates; the full RSA-scale `SysCall` stream. Ross–Selinger synthesis is likewise a **named contract**,
not a theorem — by the owner's explicit scoping decision.

---

## §7. THE DEFECT HISTORY — transferable pattern knowledge

Every one of these was real, shipped, and caught by adversarial audit rather than by the author.
You are statistically likely to commit one of them. The **tell** is what to watch for.

| defect | what happened | the tell |
|---|---|---|
| **Look-alike object** | `toEGate` sent `.call`/`.H` to identity, so theorems "about the program" were about `skip`. §1b is the same defect at the QEC layer. | Your theorem still holds if you replace the subject with a different program. |
| **Frame mismatch** | swap-free IQFT paired with a full-QFT oracle ordering — success probability 1.0000 → 0.2500. 1410 gated theorems missed it because each stage was true *in its own frame*. | Every stage checks out individually; nothing checks the pair. |
| **Renamed, not discharged** | a hypothesis was instantiated at new parameters, given a new name, reported as "discharged". Shipped twice. | The proof term passes your hypothesis straight into another theorem's hypothesis slot. |
| **Guard restates its input** | three guards certified the very defect they were written to catch. | The guard's assertion is true by construction of the thing being guarded; no adjacent negative control. |
| **Decoration conjunct** | `∃ d, d ∣ N ∧ 1 < d ∧ d < N` conjoined to a program theorem — derivable from the hypotheses with no program anywhere. | Delete the program from the statement; if a conjunct still proves, it was decoration. |
| **Vacuous side condition** | a `Valid`-shaped structure that no instance satisfies. | You never exhibited a witness, or the witness is degenerate (`N` even, `r` odd, band = the exact program). |

**Reporting contract.** An instantiated or renamed hypothesis is **not** discharged. A partial result
reported accurately is worth more than an overclaim. State plainly what you did not close and why.
Every overclaim in this project has been caught, without exception — reporting it yourself is
strictly cheaper.

---

## §8. THE PROMPT (copy-paste to start the fresh agent)

> You are continuing a Lean 4 formalization of Shor's algorithm in `<repo>` (branch
> `refactor/vanilla-shor-program-layer`). The previous phase finished a fully compiled **parametric
> PPM program** for vanilla Shor with 2249 `#verify_clean` gates; your phase lowers it to the
> **surface-code (QEC)** layer and then to the **System** layer under fixed device constraints.
>
> **Read `HANDOFF_QEC_SYSTEM_PARAMETRIC.md` in full before doing anything.** Then execute §0.1 —
> five verification commands — and report the results before planning. If any answer differs from
> what the document claims, stop and report; the plan changes.
>
> The owner's requirements, which override any default approach:
> 1. The program must be **parametric at every layer**, including QEC where the content is concrete
>    physical Clifford circuits. A flat list of a million operations is a failed design.
> 2. The program must be **pretty-printable and human-checkable** at every layer — see §4b. This is
>    possible precisely *because* it is parametric: each PPM statement becomes one logical operation
>    plus its syndrome extraction, loops stay loops, so the printout is large but finite.
> 3. **Program spec must stay completely separate from proof** — definitions in syntax/compiler
>    modules, theorems in sibling modules.
>
> Work the milestones in `§4` in dependency order. **M1 gates everything**: until the PPM→physical
> map depends on the program, every downstream theorem is about nothing (§1b). Each milestone has an
> explicit DONE WHEN and a TELL — use them.
>
> Obey §5 house rules and §6's contract boundaries. Read §7 before you report anything: those six
> defects all shipped here and were caught by audit, not by their authors.
>
> Report honestly, including what you could not close and why.
