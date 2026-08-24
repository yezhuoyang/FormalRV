# N0 — GROUND TRUTH AND THE STRUCTURAL DECISION

**Measured 2026-08-21**, against the working tree, by the commands quoted in each row. This document
re-verifies `REFACTOR_PLAN_LOWER_LAYERS.md` §0 and §3.6 D8 and records the decision N1 depends on.

**Headline: D8 is wrong as written, and the correct statement changes the shape of the gap — but
not the recommendation.** The chain is not *broken* at PPM→QEC. It **forks at `Circ`** into two QEC
IRs that never meet, and only one of them reaches System.

---

## §1 THE §0 TABLE, RE-VERIFIED

Every path and line number in the plan's §0 table was re-checked. **All of them hold.**

| claim | verdict |
|---|---|
| `PPMSymN` at `Descent/CoherentPPM.lean:152`, 11 constructors, no `call` | ✅ confirmed |
| `Circ.toPPMSymN` at `:197`, `.prim`/`.call`/general `.ctrl` → `none` | ✅ confirmed (`\| .prim _ _ \| .call _ _ _ => none`) |
| `PPMProg.render` prints all 8 `PPMStmt` constructors, zero consumers | ✅ confirmed, `PPM/Syntax/Notation.lean:140` |
| `render` prints `.correct` and `.correctQ` ambiguously | ✅ confirmed — `correctQ` with singleton monomials `[[0],[1]]` prints `c0 ^^ c1`, byte-identical to `correct [0,1]` |
| `s!"c{dst}"` needs to become `s!"c[{dst}]"` | ✅ confirmed, `Notation.lean:122` |
| `PPMProg` slot binding positional/global | ✅ confirmed, `PPM/Syntax/Program.lean` |
| `FormalRV/PPM/Syntax/Program.lean` is a zero-import leaf | ✅ confirmed |
| `QEC/Parametric/Syntax.lean` — `IdxExpr:42`, `QecStmtS:100`, `QecProgS:121` | ✅ confirmed |
| `Render.lean:142`, `RenderCheck.lean` | ✅ confirmed (`renderProgS` at `:120`) |
| `shor_full.sysprog` 1,296 B; `ge2021_coherent_lp_greedy` 4,839,046 B; 26 listings | ✅ confirmed, byte-exact |
| `shor_full.sysprog` ← hand-written `ShorSchedule.shorFullP` | ✅ confirmed, `DumpListings.lean:123` |
| `shor_compiled.sysprog` ← `Compile.sched … shorI` | ✅ confirmed, `DumpListings.lean:132` |
| `shorI` is hand-written | ✅ confirmed — `ShorIndexed.lean:153`, `def shorI : QecProgS := .seq modExpI iqftI` |

⚠ One correction of type, not of substance: `shorI : QecProgS`, **not** `QECProg`. `Compile.sched`
(`System/Compile.lean:835`) consumes `QecProgS` directly. `QECProg` is a *parallel* target
(`Kernel/Compile.lean:109 compileK : QecProgS → QECProg`) used by the CainXu headline theorems, not by
the listing emitter.

---

## §2 ⚠⚠ D8 IS REFUTED AS WRITTEN — THE ACTUAL TOPOLOGY

The plan says: *"There is **no `PPMProg → QecProgS`** and **no `PPMProg → QECProg`** anywhere in the
tree."* Both of those literal claims are **true**. The prompt's gloss — *"the chain is broken at
PPM→QEC"* — is **false**. There is a live, exercised PPM→QEC arrow.

```
                    ┌── PPMSymN ──elab──▶ PPMProg ──lowerProg──▶ QecProg ──expandProg──▶ PhysCircuit
                    │   Descent/          PPM/Syntax/  QEC/Parametric/Lower.lean:219        ▲
                    │   CoherentPPM:152   Program:113                                  DEAD END:
   Circ ────────────┤                                            = List QecStmt        never reaches
   GateLang:401     │                                            Lower.lean:156        System
   (.prog-bound)    │
                    └── lowerCirc ──▶ QecProgS ──compileK──▶ QECProg
                        System/          QEC/Parametric/     Kernel/Compile:109
                        ShorToQec:87     Syntax.lean:121
                        ⚠ LEGACY,             │
                        bypasses PPM          └──sched/schedInit──▶ SysProg ──pretty──▶ .sysprog
                                                 System/Compile:835,861
```

**Four measured facts the plan does not state:**

1. **`PPMProg → QecProg` EXISTS and is LIVE.** `lowerProg` (`QEC/Parametric/Lower.lean:219`)
   dispatches on **all eight** `PPMStmt` constructors; `compileToPhysical` (`:266`) closes it to
   `PhysCircuit`. It has a working instance: `cnotQEC : QecProg := lowerProg cnotBoard 3 cnotPPM 0`
   (`QEC/Parametric/Cnot.lean:104`), with a **positive-identification** theorem `cnotQEC_shape` by
   `rfl` (`:111`) — not an inequality that a silent failure would satisfy.

2. **There are TWO DISJOINT QEC IRs.** `QecProg = List QecStmt` (ground, `Lower.lean:156`) and
   `QecProgS`/`QecStmtS` (parametric, `Syntax.lean:100,121`). Grep for any map between them returns
   nothing; `QEC/Semantics/Adapt.lean:9` documents the same absence for `QECProg`/`QecProgS`.

3. **⚠ The parametric IR is STRICTLY WEAKER than the ground one it "mirrors".** `QecStmtS`'s
   docstring says it *"mirrors `QecStmt`"*. It does not:

   | ground `QecStmt` (Lower.lean:134) | parametric `QecStmtS` (Syntax.lean:100) |
   |---|---|
   | `meas` `measSel` **`measSel2`** `magicT` `magicCCZ` `frameUpd` `condFrame` **`condFrameQ`** `failed` | `meas` `measSel` `magicT` `magicCCZ` `frameUpd` `condFrame` |

   `measSel2` and `condFrameQ` have **no parametric counterpart**. So a `PPMProg → QecProgS` arrow
   cannot even be *typed* today for two of the eight `PPMStmt` constructors — it is a type widening,
   not a function.

4. **`Circ → QecProgS` already exists** (`lowerCirc`, `ShorToQec.lean:87`) — it reaches the System
   rail *without passing through PPM at all*, and its own allowlist entry marks it `LEGACY`
   (`FormalRV/QParam/SEMANTICS_ALLOWLIST.txt:86`). ⚠ Nine of its eighteen arms lower to `.skip`.

⇒ **The missing edge is `PPMProg → QecProgS`, specifically** — not "PPM→QEC". Naming it correctly
matters because it tells you the work is *reconciling two QEC IRs*, which is a much larger and
riskier job than *writing one compiler*.

---

## §3 THE DECISION

### Option (a) — build the `PPM → QEC` arrow

**Real cost, from §2.3:** this is not one function. It requires, in order:

1. Widening `QecStmtS` with `measSel2` and `condFrameQ` to reach parity with `QecStmt`.
2. A story for four `PPMSymN` constructors `QecProgS` cannot express: `ite` (`QecProgS` has no
   conditional), `embed` (no offset node — must be pushed into every `IdxExpr`), `forRangeH` and
   `forRangeDown` (only `forRange` exists).
3. Re-proving everything downstream of the widened type: `compileK` (`Kernel/Compile.lean:109`),
   the `Discipline.extractionOK` chain, and `Audit/CainXu2026/ShorCompiledHeadline.lean`, which
   carries **published magic-state numbers** (`progMagic rsaEnv (compileK L d shorI) = 297700515840`,
   `:182`).
4. An amendment to `check_semantics_rails.py`'s allowlist — which is **currently broken** (§4).

**Blast radius: a type that feeds published figures.** ⚠ Rule "ask before anything that moves a
published number" applies directly. Estimate: **3–5 sessions**, and it makes N1 — a *readability*
milestone — hostage to a type-reconciliation the owner did not ask for.

### Option (b) — demonstrate each layer on its own program, name the gap ★ RECOMMENDED

Take the strongest object that already exists at each layer, bind it to a readable source file, and
record the missing edge honestly.

| layer | subject | why it is the right one |
|---|---|---|
| **PPM** | `cnotPPM` (`Cnot.lean:86`) + `DJ.prog` via `toPPMSymN` | 5 statements; already lowers to QEC with a `rfl` positive-ID; DJ is `H`/`CX`/`measure`, inside `toPPMSymN`'s coherent fragment |
| **QEC** | the `QecProgS` that `Render.lean:120` already prints | the printer to invert exists, and `RenderCheck` already states the two acceptance properties |
| **System** | `shor_full.sysprog` (1,296 B, parametric) | the "parametric human-readable syntax" the owner asked for already exists |

**Cost:** the L0–L4 phases as planned, minus the arrow. **Does not touch any published number.**

**What (b) must write down, and this is the point of the option:** the gap is *four* facts, not one —
that `PPMProg → QecProgS` is absent; that a `PPMProg → QecProg → PhysCircuit` rail exists but
dead-ends; that `QecStmtS` is missing two constructors the ground IR has; and that the shipped
System listing descends from a hand-written `shorI`, not from anything the logical layer compiled.

### ⇒ Recommendation: **(b)**, with the gap stated as §2 states it

My finding **strengthens** the case for (b). The plan recommended (b) believing the edge was merely
unwritten. It is worse than that — it is unwritten *and* the target type cannot receive it. Building
it under N1 would mean widening a QEC type that published magic-state figures depend on, in service
of a milestone the owner framed as *"readability-and-binding, not mathematics"*.

---

## §4 ⚠⚠ TWO CI GATES ARE RED BEFORE ANY WORK — ONE IS A SILENT REGRESSION

Measured with `PYTHONIOENCODING=utf-8` (without it, `check_semantics_rails.py` dies on a `cp1252`
encode of `→` — a Windows-only crash that masks its real verdict):

| gate | exit | state |
|---|---|---|
| `check_layering.py` | 0 | ✅ green |
| `check_one_grammar.py` | 0 | ✅ green — 5 `.prog`, 1 parser, 1 printer |
| `check_specs_parsed.py` | 0 | ✅ green |
| `check_system_ledger.py` | **1** | ❌ known-red; `FormalRV.System.SurfacePPMListing` is on no ledger row |
| `check_semantics_rails.py` | **1** | ❌ ⚠ **BROKEN GATE — not a content failure** |

### The regression, exactly

`scripts/check_semantics_rails.py:67`:

```python
ALLOWLIST = os.path.join(ROOT, "FormalRV", "Lang", "SEMANTICS_ALLOWLIST.txt")
```

`FormalRV/Lang/` **no longer exists** — it was renamed to `FormalRV/QParam/`. The file is at
`FormalRV/QParam/SEMANTICS_ALLOWLIST.txt`. `read_allowlist()` returns `[]` for a missing path
(`:377-378`) **without erroring**, so the gate reports:

```
39 semantic rail(s) detected, 0 allowlisted.
ONE-SEMANTICS CHECK FAILED: 39 NEW semantics for `Circ`.
```

It is flagging `Circ.toBaseCom`, `Circ.denote` and `Circ.toPPMSymN` — the **canonical** rails — as
violations. The arithmetic confirms the diagnosis: the allowlist file holds exactly **39**
non-comment entries, `ALLOWLIST_BUDGET = 39` (`:84`), and **39** rails are detected.

⇒ **One-line repair**, `"Lang"` → `"QParam"`, should restore `39 allowlisted` and turn the gate
green *with its teeth back*. ⚠ `scripts/check_*.py` is a **contended file** under §0 — **not edited;
awaiting confirmation.**

⚠ **This gate has been vacuously red since the rename**, which is worse than vacuously green: a
blanket failure trains everyone to ignore it, and trap #4 of the working prompt ("a new
`Circ → PPM`-shaped declaration FAILS CI") is currently **unenforceable** — every declaration fails
it equally.

---

## §4b ⚠ L0 IS UNDER-PRICED BY THE PLAN — BY A FUNCTION, NOT A LINE

The plan (§4 Phase L0) prices `PPMSymN` gaining `call` as *"one constructor on a `Descent/`
inductive + its arms in `PPMSymN.rots`/`elab`/`events`"*. Measured against the code, that is wrong
in three ways:

1. **`rots` and `elab` do not exist on `PPMSymN`.** The only traversal is
   `PPMSymN.events` (`CoherentPPM.lean:245`). `rots`/`elab` are `PPMSym`'s (`Parametric.lean`), a
   *different* type. So the arm count is one, not three.

2. **⚠ But a `PPMSymN.place` is REQUIRED, and the plan does not mention it.** `Circ.expand1`
   (`GateLang.lean:862`) says *"THE PLACEMENT IS REALISED HERE, and ONLY here — inlining is what
   turns a map on a call into wire indices"*, and does it with `Circ.place m body`
   (`GateLang.lean`, 12 arms). A `PPMSymN.call` carrying a `MapExpr` must realise that map on a
   **`PPMSymN`** body at inline time ⇒ a new `PPMSymN.place : MapExpr → PPMSymN → Option PPMSymN`,
   which must remap `RotSym`'s `PFactor.qubit` fields, `meas`'s `q` and `c`, and `cond`'s `c`.
   ⚠ It must reproduce `Circ.place`'s live trap verbatim: *"`k` IS NOT A WIRE"* — `RotSym.exp` is a
   depth, and mapping it is the `Rz 5 8`-instead-of-`Rz 5 3` corruption a slot-blind traversal
   produces.

3. **The `events` arm needs a gadget environment `events` does not take.** Its signature is
   `(env : VarEnv) (aenv : ArrEnv) (off : Nat)`. Inlining a call needs the gadget table.
   ⚠ Returning `[]` for an unresolvable call is **not** an option — it is exactly the silent-default
   vacuity of trap #9 (`[]` schedules, serialises, and makes every count zero). The refusal must be
   loud, and the natural place for it is a **PPM gadget environment** built once by mapping
   `Circ.toPPMSymN` over `GadgetEnv`, so a gadget that leaves the coherent fragment refuses at
   env-construction time rather than silently emitting nothing.

**Also to update, not mentioned:** `CoherentPPM.lean:589` and `:592` are `#guard`s asserting
`(Circ.toPPMSymN (.call …)).isNone`. L0 **inverts both** — they become the negative controls that
must be rewritten into positive identifications, or the phase has removed its own detector.

⇒ Re-priced: **L0 is one constructor + one arm + one new 12-arm function + an environment
threading + two `#guard` inversions.** Still one focused session, but not the line-edit the plan
implies, and the `place` function is where the correctness risk lives.

## §5 WHAT N1 INHERITS

* `TRUST_BOUNDARY.md` **does not exist** (`find` returns nothing) — it is a new file, not an edit.
* `SOURCE_BINDING.md` **does not exist** either; D6's two prohibitions have nowhere to live yet.
* The PPM printer's two pre-inversion repairs are confirmed real: the `c[…]` spelling and the
  `correct`/`correctQ` ambiguity.
* `Cnot.lean` is the best-shaped starting object in the whole lower stack: small, live, positively
  identified, and it already crosses the PPM→QEC edge that *does* exist.
