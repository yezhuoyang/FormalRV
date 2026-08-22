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
| `KProg` / `KStmt` | `QEC/Kernel/Syntax.lean:163,241` | **42** | ★ most live; target of `compileK` |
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

`QecProgS` (21) is the parametric syntax; `KProg` (42) is its compile target via `compileK`. Those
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

## §4 WHAT CHANGED FROM MY EARLIER ADVICE, AND WHY

| I said | measurement | corrected |
|---|---|---|
| retire `QecProgS`, parameterise the ground `QecProg` | `QecProgS` 21 users, `QecProg` 1 | **retire `QecProg`**; widen `QecProgS` |
| the PPM target is `PPMSymN` (following the plan) | `PPMSymN` 0 users, no semantic theorem; `PPMSym` 7 users, holds the anchor | `PPMSymN` must **earn** the role by re-proving the square and the anchor first |
| "two disjoint QEC IRs" | there are **8** at QEC, **8** at PPM | the fork is not binary; most are near-dead and retirable |

I flagged the §7 alternative as uncosted when I wrote it. Costing it reversed it. The code won.
