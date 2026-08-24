# N2 DESIGN — THE `PPM → QEC` ARROW (option (a)), COSTED AND NOT IMPLEMENTED

**Written 2026-08-21**, as the N2 deliverable of the confirmed N0 decision *"(b) now, (a) scoped as
N2 work"*. Ground truth is `N0_GROUND_TRUTH_AND_DECISION.md` §2. **Nothing here is implemented.**

Everything below is measured against the tree unless marked *judgement*.

---

## §1 THE GAP, STATED EXACTLY

The missing edge is **`PPMProg → QecProgS`**, not "PPM→QEC". A PPM→QEC arrow already exists and is
live — `lowerProg` (`QEC/Parametric/Lower.lean:219`), instanced at `Cnot.lean:104` with a `rfl`
positive-identification. It lands in the **ground** IR `QecProg = List QecStmt` and dead-ends at
`PhysCircuit`. The **parametric** IR `QecProgS` is the one that reaches System
(`sched`/`schedInit` → `SysProg` → `.sysprog`), and nothing from PPM reaches it.

```
PPMProg ──lowerProg──▶ QecProg  ──expandProg──▶ PhysCircuit        EXISTS, live, dead-ends
PPMProg ─────?───────▶ QecProgS ──compileK────▶ QECProg              MISSING  ← this document
                              └──sched────────▶ SysProg ──▶ .sysprog
```

⇒ **The work is not "write a compiler". It is "reconcile two QEC IRs, then write a compiler."**

---

## §2 ⚠ THE BLOCKING FACT: `QecStmtS` IS STRICTLY WEAKER THAN `QecStmt`

`QecStmtS`'s docstring (`QEC/Parametric/Syntax.lean:100`) claims it *"Mirrors `QecStmt`
(`Lower.lean`) but over symbolic wires."* **It does not.**

| # | ground `QecStmt` (`Lower.lean:134`) | parametric `QecStmtS` (`Syntax.lean:100`) |
|---|---|---|
| 1 | `meas (dst) (supp)` | `meas (dst) (op : LogicalOp)` ✅ |
| 2 | `measSel (dst) (sel) (st se)` | `measSel (dst) (sel) (opThen opElse)` ✅ |
| 3 | **`measSel2 (dst) (s1 s2) (a b c d)`** | ❌ **ABSENT** |
| 4 | `magicT (q) (magic) (supp)` | `magicT (q magic)` ✅ |
| 5 | `magicCCZ (a b c) (sa sb sc)` | `magicCCZ (a b c) (mA mB mC)` ✅ |
| 6 | `frameUpd (P)` | `frameUpd (op)` ✅ |
| 7 | `condFrame (par) (thn) (els)` | `condFrame (parity) (thn)` ⚠ **no `els` branch** |
| 8 | **`condFrameQ (mons) (thn) (els)`** | ❌ **ABSENT** |
| 9 | `failed (msg)` | ❌ absent — *by design*, see §5 |

Three defects, in descending severity:

* **(A) `measSel2` has no parametric form.** `PPMStmt.measureSel2` is a real constructor that
  `lowerProg` handles (`Lower.lean:193-201`). Any `PPMProg` containing one **cannot be typed** into
  `QecProgS`.
* **(B) `condFrameQ` has no parametric form.** Same argument for `PPMStmt.correctQ`.
* **(C) `condFrame` silently drops the `else` branch.** The ground form carries `els`; the
  parametric form does not. ⚠ **This is a live latent defect independent of this design** — any
  `PPMStmt.correct par thn els` with a non-empty `els` loses it on the parametric route. It is
  invisible today only because nothing takes that route.

⇒ **Two of the eight `PPMStmt` constructors are untypeable, and a third is lossy.** The arrow is
blocked at the type level before a single line of compiler is written.

---

## §3 THE FOUR STRUCTURAL MISMATCHES ABOVE THE STATEMENT LEVEL

If the source is `PPMSymN` (the parametric PPM object, as Phase L0 leaves it) rather than the ground
`PPMProg`, four `PPMSymN` constructors have no `QecProgS` counterpart. `QecProgS` has exactly four:
`skip | stmt | seq | forRange`.

| `PPMSymN` | `QecProgS` | resolution | cost |
|---|---|---|---|
| `ite (cond : GPred) thenB elseB` | ❌ no conditional node | ⚠ **cannot be preserved.** Either widen `QecProgS` with `ite`, or resolve at compile time against a parameter environment — which **destroys parametricity**, the property `RenderCheck` exists to test | widen: +1 constructor, +renderer arm, +parser arm |
| `embed (off : GExpr) body` | ❌ no offset node | push the offset into every `IdxExpr` of the body — a traversal, and the same *"`k` is not a wire"* trap as `PPMSymN.place` | new ~8-arm shift traversal |
| `forRangeH v lo hi body` | only `forRange` | normalise — ⚠ requires knowing `forRangeH`'s semantics differ from `forRange` only in inclusivity; **verify before assuming** | small, but needs a proof |
| `forRangeDown v hi body` | only `forRange` | reverse-order normalisation. ⚠ **Order matters**: these are non-commuting quantum operations, so this is not a re-indexing but a semantic obligation | needs a theorem |
| `gate (g : GateS)` / `rot (r : RotSym)` | ❌ no arm | **not a mismatch — a layer boundary.** `QecStmtS` is measurement-form only. These must already have been compiled to Pauli-product measurements *before* the arrow, i.e. the arrow's source is post-`lowerRot`, not `PPMSymN` raw | — |

★ **The last row is the important one and it re-frames the phase:** the arrow's honest domain is a
`PPMProg`-shaped (measurement-form) object, so `PPMSymN`'s rotation leaves must be lowered first.
That lowering exists (`CoherentPPM.lean:418 lower`, `:425 lowerPooled`) but returns
`Option PPMProg` — **ground**, not parametric. ⚠ So building the parametric arrow *also* requires a
parametric rotation-lowering, which does not exist.

---

## §4 DOWNSTREAM RE-PROOF COST — ⚠ THIS IS WHERE THE RISK IS

Widening `QecStmtS` (§2) forces a re-proof of every total function over it. Measured consumers:

| site | what breaks | ⚠ risk |
|---|---|---|
| `QEC/Kernel/Compile.lean:90 compileStmt` | non-exhaustive match on the new constructors | mechanical |
| `QEC/Kernel/Compile.lean:109 compileK` | via `compileStmt` | mechanical |
| `QEC/Parametric/Render.lean:120 renderProgS` | new arms must print — ⚠ **and must not print ambiguously**, which is the `RenderCheck` blindness property | needs the `RenderCheck` detector to still fire |
| `System/Compile.lean:397 schedStmt` | new syscall emission per new constructor | **⚠ moves the schedule** |
| `System/Compile.lean:437 schedIn`, `:835 sched`, `:861 schedInit` | via `schedStmt` | **⚠ moves listings** |
| `QEC/Parametric/{Wellformed,LoopSound,ResourceLayers,PhysicalResource}.lean` | totality lemmas | moderate |
| `Audit/CainXu2026/ShorCompiledHeadline.lean` | `compileK_touchesBoard` (`:68`) and `magic_eq_merges` (`:101`) are **structural inductions over `QecProgS`** — each new constructor is a new case | **⚠⚠ PUBLISHED NUMBERS** |
| `Audit/CainXu2026/FaithfulSchedule.lean:126` | magic bound against `compileK L d shorI` | **⚠⚠ PUBLISHED NUMBERS** |

⚠⚠ **`ShorCompiledHeadline.lean:182` proves
`progMagic rsaEnv (compileK L d shorI) = 297700515840`.** Widening the type `shorI` inhabits puts a
published magic-state figure inside the blast radius. Under the working prompt's rule *"ask before
anything that moves a published number"*, **this phase requires explicit owner sign-off before it
starts**, separately from the N0 decision.

⚠ **And the listings.** If `schedStmt` gains arms, `Compile.sched` is no longer the same function;
`shor_compiled.sysprog` must be regenerated and the ftq_vm differential harnesses re-run at their
documented case counts.

---

## §5 A DESIGN CONSTRAINT THE GROUND IR SATISFIES AND THE PARAMETRIC ONE MUST NOT COPY

`QecStmt` has a `failed (msg)` constructor; `QecStmtS` has none. **Keep it that way.**

`Lower.lean`'s `.failed` emits the **empty** circuit (`QecStmt.selected` returns `[]` for it), so a
silently-failed lowering satisfies every inequality-shaped resource check — the exact vacuity of
trap #9. `Cnot.lean` works around it by identifying the output **positively** (`cnotQEC_shape`, by
`rfl`, `:111`) rather than by bounding it.

⇒ *Judgement:* the parametric arrow should be `PPMProg → Option QecProgS`, refusing **loudly** in
the `Option`, never `QecProgS`-with-a-failure-node. That makes refusal unrepresentable in the
output type, which is strictly stronger than `Cnot.lean`'s workaround and costs nothing.

---

## §6 SEQUENCED PLAN AND COST

| step | work | *judged* size | gate |
|---|---|---|---|
| **A1** | Widen `QecStmtS` with `measSel2`, `condFrameQ`, and the missing `condFrame` `els` branch (§2) | 1 session | all consumers in §4 compile |
| **A2** | Re-prove the §4 table's structural inductions, **`ShorCompiledHeadline` last and deliberately** | 1–2 sessions | `#verify_clean` restored; **the 297700515840 figure unchanged, and shown to be unchanged** |
| **A3** | Parametric rotation-lowering `PPMSymN → PPMProg`-shaped-but-symbolic (§3, last row) | 1 session | — |
| **A4** | The arrow itself, `→ Option QecProgS`, refusing loudly (§5) | 1 session | positive identification by `rfl` on `cnotPPM`, in the shape of `cnotQEC_shape` |
| **A5** | The anchor theorem — `AnchoredVia φ`, one key, following `toPPMSym_elab_magicT` | 1 session | RHS mentions only the **source**, so an erasing compiler fails it (`erasing_compiler_is_not_anchored`) |
| **A6** | Regenerate `shor_compiled.sysprog`; re-run ftq_vm harnesses at documented counts | 0.5 session | byte-diff reviewed, not just "tests pass" |

**Total: 5.5–6.5 sessions** *(judgement)*, versus the plan's implied "build the arrow".

**Prerequisites, both hard:**
1. Phase **L0** must land first — the arrow's source object is `PPMSymN` with `call`, and L0 is
   itself re-priced in `N0_GROUND_TRUTH_AND_DECISION.md` §4b.
2. **Owner sign-off on §4's published-number exposure**, obtained separately.

---

## §7 THE ONE THING TO DECIDE BEFORE STARTING A1

**Is `QecProgS` the right target at all?**

The evidence that it may not be: it is missing two constructors its own docstring claims to mirror;
it silently drops a branch (§2 C); it has no conditional; and the only program that inhabits it for
Shor — `shorI` — is **hand-written** (`ShorIndexed.lean:153`), which is the same defect
`check_prog_sole_source.py` polices at the logical layer.

The alternative *(judgement, not measured)*: make the **ground** rail parametric instead — give
`QecProg`/`QecStmt`, which already receives PPM correctly and already has all eight arms, a symbolic
index type, and retire `QecProgS`. That inverts the work from "widen the weak IR to match the strong
one" to "parameterise the strong one", and it would delete a rival IR rather than grow one — which
is ruling **R-2** (*as few languages as possible*) applied to the QEC layer.

⚠ **I have not costed this alternative** and it would touch `sched`, so it is not a
recommendation — it is the question I would want answered before spending A1–A2 widening a type
whose claim to be authoritative is weak.
