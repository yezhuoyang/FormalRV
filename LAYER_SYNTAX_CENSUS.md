# ONE SYNTAX PER LAYER — CENSUS, AND THE CORRECTED UNIFICATION PLAN

**Measured 2026-08-21** against the working tree. Written in response to the owner's directive
*"make sure there is unique Syntax at each layer"*.

⚠⚠ **THIS DOCUMENT RETRACTS MY OWN §7 RECOMMENDATION** in `N2_DESIGN_PPM_TO_QEC_ARROW.md`. I
proposed retiring `QecProgS` in favour of the ground `QecProg`. **Liveness refutes it**: `QecProgS`
has **21** users, `QecProg` has **1**. Retiring the 21-user IR for the 1-user IR is backwards. The
corrected plan is §3.

Counts are files under `FormalRV/` mentioning the type, **excluding its defining module**
(`grep -rlE "\bTYPE\b" --include=*.lean FormalRV | grep -v <defining file> | wc -l`).

---

## §1 THE CENSUS — 8 PPM SYNTAXES, 8 QEC, 6 SYSTEM

### PPM layer

| syntax | where | users | verdict |
|---|---|---|---|
| `PPMProg = List PPMStmt` | `PPM/Syntax/Program.lean:66,111` | **95** | ★ **the unique GROUND syntax.** Settled |
| `PPMSym` | `Descent/Parametric.lean:40` | **7** | carries the PROOFS (§2) |
| **`PPMSymN`** | `Descent/CoherentPPM.lean:152` | **0** | ⚠ **GREEN AND DEAD** (§2) |
| `PPMProgN = List PPMStmtN` | `Descent/PPMProgN.lean:123,152` | 10 | rival |
| `LProg = List LStmt` | `PPM/Syntax/Layered.lean:64,88` | 3 | rival; named a rail IR by `check_semantics_rails` |
| `PPMProgram = List PPMCommand` | `PPM/Compiler/CircuitFragment…:145` | 6 | rival |
| `StabProgram = List StabOp` | `PPM/Compiler/StabProgram.lean:47,54` | 5 | rival |
| `MagicPPMProgram` | `PPM/Magic/CircuitToPPMToffoliMagic.lean:89` | — | rival |

⇒ **8, not the "four rival PPM program types" of plan §5 Q3.** The plan under-counts by half.

### QEC layer

| syntax | where | users | verdict |
|---|---|---|---|
| `QECProg` / `QECStmt` | `QEC/Kernel/Syntax.lean:163,241` | **42** | ★ most live; target of `compileK` |
| `QecProgS` / `QecStmtS` | `QEC/Parametric/Syntax.lean:100,121` | **21** | ★ **the unique PARAMETRIC syntax.** Reaches System |
| `PhysCircuit = List PhysOp` | `QEC/Circuit/PhysCircuit.lean:58,67` | 30 | physical layer — not a rival, a lower tier |
| `LSProg` | `QEC/Parametric/Surgery.lean:94` | 5 | rival |
| **`QecProg = List QecStmt`** | `QEC/Parametric/Lower.lean:134,156` | **1** | ⚠ **RETIRE** — sole user is `Cnot.lean` |
| `PhysProgS` / `PhysStmtS` | `QEC/Parametric/PhysProg.lean:56,63` | 1 | near-dead |
| `BatchProg` | `QEC/Semantics/BatchCompile.lean:47,53` | 1 | near-dead |
| `GCirc` / `GOp` | `QEC/Semantics/GadgetCirc.lean:55,64` | 1 | near-dead |

⚠ **Name hygiene, not a rival IR:** `QEC/FrontendAlgebraic.lean:129` declares
`abbrev Circ := List Nat` — a circulant ring element for the LP codes. It is **not** a program
syntax, but it **shadows the logical layer's flagship type name** inside `QEC/`. Rename to
`Circulant`; cost is local.

### System layer

`SysProg` (`System/SysProg.lean:223`) is the program syntax. `SysCall`/`SysCallKind`
(`Core/Architecture.lean:118,150`), `SchedOp` (`Schedule.lean:129`), `DeviceOp`/`OpKind`
(`DeviceLane/DeviceSchedule.lean:44,55`), `RoutedOp`, and `QECProgram = List QECEvent`
(`Compile/QECScheduleToSystem.lean:65`) are **records and event types, not rival program grammars** —
they need a liveness pass before any are called rivals. ⚠ Not yet measured; do not act on this row.

---

## §2 ⚠⚠ THE PLAN'S CHOSEN PPM TARGET IS THE DEAD ONE

`REFACTOR_PLAN_LOWER_LAYERS.md` Phases L0 and L1 both target **`PPMSymN`**. Measured:

* **`PPMSymN` has ZERO users** in `FormalRV/`. Its only consumer repo-wide is
  `scripts/DumpGE2021Coherent.lean` — a dump tool outside the library.
* **`PPMSym` has 7**, and they are the load-bearing ones:
  `Contract/Instances/CompilerIR.lean` (the `ParametricSquare`) · `Descent/ParametricDenote.lean`
  (**the anchor theorem `toPPMSym_elab_magicT`, `#verify_clean` at `:251`**) ·
  `QEC/Parametric/RenderCheck.lean` (**the acceptance gates the plan names**) ·
  `System/PPMListing.lean` · `Audit/CainXu2026/CainXuPPMSym.lean` · `Descent/AngleDepth.lean` ·
  `Descent/CoherentPPM.lean`.

**But `PPMSymN` is the more expressive one, and deliberately so.** Its header states `PPMSym`
refuses eight constructors — `H`, `Rz`, `measure`, `cif`, `ctrl`, `call`, `prim`, `inv` — *"which is
exactly why the shipped PPM listings are of `shorArith` … and not of a Shor program."* `PPMSymN`
adds the coherent fragment.

⚠ **And it explicitly declines the proofs.** `CoherentPPM.lean:82`: *"**No semantic theorem.**
`PPMSym`'s `sqAt` commuting square is not re-proved here"* — §3 offers a **numeric** `#guard`
counterpart instead.

⇒ **The fork is expressiveness vs. proof, and it is exactly the "green and dead" pattern**: the
expressive sibling has no consumer *because* it has no theorem, and it has no theorem because
nobody consumed it. This is the single most important thing the census found, and the plan does not
mention it.

---

## §3 THE CORRECTED PLAN — ONE SYNTAX PER LAYER

**Principle, from the evidence: keep the syntax that carries the PROOFS, and give it the
EXPRESSIVENESS. Never the reverse.** Deleting a proved IR to adopt an unproved one trades a
`#verify_clean` for a `#guard`.

### PPM — make `PPMSymN` unique by *earning* it, not by declaring it

1. Re-prove `PPMSym`'s `sqAt` commuting square on `PPMSymN` (`CoherentPPM.lean:82` declines it).
2. Re-prove the anchor `toPPMSym_elab_magicT` (`ParametricDenote.lean:94`) on `PPMSymN`. ★ This is
   the theorem the whole refinement spine is built from — it must not be lost in the merge.
3. Re-point the 7 `PPMSym` users; delete `PPMSym`.
4. **Then** Phase L0 (`call`), re-priced in `N0_GROUND_TRUTH_AND_DECISION.md` §4b.

⚠ **If step 1 or 2 fails, `PPMSym` stays and `PPMSymN` is the one retired.** The proofs decide,
not the constructor count. This is a real fork, not a formality.

### QEC — ★ the widening you signed off on IS the unification

`QecProgS` (21) is the parametric syntax; `QECProg` (42) is its compile target via `compileK`. Those
two are a **pipeline, not a rivalry**. The rival is `QecProg` (1 user).

★ **The convergence:** `QecProg` exists only because `QecStmtS` cannot express what `QecStmt` can —
`measSel2`, `condFrameQ`, and `condFrame`'s `else` branch
(`N2_DESIGN_PPM_TO_QEC_ARROW.md` §2). **So widening `QecStmtS` to full parity — the work you
approved — is simultaneously what lets `QecProg` be deleted.** One change, two results:

1. Widen `QecStmtS` with `measSel2`, `condFrameQ`, and `condFrame`'s `els`.
2. Re-point `Cnot.lean` (the sole `QecProg` user) onto `QecProgS`, keeping `cnotQEC_shape`'s
   **positive identification by `rfl`** — that theorem is the model for the arrow's acceptance test.
3. Delete `QecProg` / `QecStmt`.
4. **Do not** give `QecStmtS` a `failed` constructor. The arrow is `→ Option QecProgS`, refusing
   loudly (`N2_DESIGN…` §5).
5. Then the arrow itself, and the `AnchoredVia` anchor.

⚠ Blast radius unchanged from `N2_DESIGN…` §4 — including
`ShorCompiledHeadline.lean:182`'s published `297700515840`. **Your sign-off covers this**; the
obligation is to show the figure *unchanged*, not merely to keep it compiling.

### System — measure before acting

`SysProg` is the syntax. The other six are probably records, not grammars. **Not yet measured** —
no action until they are.

---

## §3b ⚠⚠ RULING R-2 IS UNIMPLEMENTABLE AS STATED — A DECIDED RULING vs A HARD CI RULE

R-2 says *"`IdxExpr` (`QEC/Parametric/Syntax.lean:42`) is a **fourth** arithmetic language and is
**deleted**, merged into `GExpr`."* **It cannot be, today.**

* `GExpr` is declared at `FormalRV/Shor/Program/GateLang.lean:40`.
* `scripts/check_layering.py:90` — `("R2", "FormalRV/QEC/**/*.lean", ("FormalRV.Shor.",
  "FormalRV.Audit."), ())` — forbids **any** file under `FormalRV/QEC/` importing
  `FormalRV.Shor.*`. The trailing `()` is the exceptions list: **empty**.
* Measured: **zero** files under `FormalRV/QEC/` import `FormalRV.Shor.*` today. The rule is live
  and currently clean, so this is not a pre-existing violation to widen — it is a wall.

★ `Syntax.lean:22-24` already says so, in the module the ruling targets: *"`GExpr` … this module
does **NOT** reuse it — because it cannot. `check_layering.py:90` makes R2 a HARD rule … `IdxExpr`
is therefore the QEC layer's own, deliberately minimal, and the duplication is recorded here rather
than hidden."* ⇒ **The duplication R-2 orders deleted is a documented, deliberate consequence of a
layering rule.** The plan did not reconcile the two.

**Three routes, for the owner:**

| route | cost | verdict |
|---|---|---|
| **(a) Extract `GExpr` into a zero-import leaf** both layers may import | surgical if only `GExpr`/`GPred` move; ⚠ `GateLang.lean` is a 569-module reverse closure and a **contended** file | ★ **recommended** — and the plan's own §3.6 **D1** proves the shape works: `QParamSpec/QParamExpr.lean` (home of `SExpr`) has **zero `import FormalRV` lines**, which is exactly why the spec surface can serve all four layers. Do for `GExpr` what was already done for `SExpr` |
| (b) Amend R2 with an exception | one line, but it is the rule that keeps QEC free of the logical layer | trades a structural guarantee for a convenience |
| (c) Keep `IdxExpr`; read R-2 as *one expression language per layer* | zero | honest, but R-2 then means something weaker than it says, and that should be written down |

⚠ **Route (a) touches a contended file and needs agreement before it starts** (§0 of the working
prompt). None of the three is started.

## §3c ⚠ THE QEC WIDENING IS NOT SELF-CONTAINED — IT PROPAGATES INTO `QECProg`

`N2_DESIGN_PPM_TO_QEC_ARROW.md` §4 prices `compileStmt` (`Kernel/Compile.lean:90`) as
**"mechanical"**. ⚠ **That estimate is wrong**, found by attempting the widening:

* `QECStmt.condMerge (sel : List IdxExpr) (tgtT tgtE : LTarget)` (`Kernel/Syntax.lean:176`) carries
  **one** selector and **two** branches.
* `QecStmtS.measSel2` needs **two** selectors and **four** branches.

So a `measSel2` cannot be compiled to `QECProg` without one of:

1. **widening `QECStmt.condMerge`** to an n-way form — ⚠ `QECProg` has **42** users, the most live IR
   at the QEC layer; or
2. **a lossy 4→2 encoding**, e.g. `condMerge (sel1 ++ sel2) (t00 ++ t01) (t10 ++ t11)`. ⚠ The
   *grounding* is defensible — `condMerge`'s own docstring says the monitor *"cannot know which
   branch will run"* and grounds it to a merge over the **union**, and `LTarget = List LFactor`
   with a per-factor axis makes the union expressible. But the **syntax** would then record a
   two-way choice where the program makes a four-way one, and any later theorem about *which*
   branch runs would be false of it.

⇒ **This is a genuine fork requiring the owner's decision**, and it is why the widening is not
landed. I reverted the `QecStmtS` edit rather than leave the tree non-compiling and unverified.

## §4 WHAT CHANGED FROM MY EARLIER ADVICE, AND WHY

| I said | measurement | corrected |
|---|---|---|
| retire `QecProgS`, parameterise the ground `QecProg` | `QecProgS` 21 users, `QecProg` 1 | **retire `QecProg`**; widen `QecProgS` |
| the PPM target is `PPMSymN` (following the plan) | `PPMSymN` 0 users, no semantic theorem; `PPMSym` 7 users, holds the anchor | `PPMSymN` must **earn** the role by re-proving the square and the anchor first |
| "two disjoint QEC IRs" | there are **8** at QEC, **8** at PPM | the fork is not binary; most are near-dead and retirable |

I flagged the §7 alternative as uncosted when I wrote it. Costing it reversed it. The code won.
