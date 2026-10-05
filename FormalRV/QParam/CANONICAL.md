# THE CANONICAL PROOF PATH FOR `Circ`

**Status:** derived from what already works, not decreed. Every arrow below is a function that ships
today; every justification is a theorem that is already `#verify_clean` in this tree, or is named in
§F as a missing lemma with its signature. Where this document contradicts `NORM.md`, this document
is later and `NORM.md` §1/§3 are stale — see §0.4.

**Companion documents.** `NORM.md` (the one-semantics rule + the checker), `SPEC_NORM.md` (the
W/S/A/R/N spec format), `SPECS.md` / `SPECS_SHOR.md` (the specs themselves),
`SEMANTICS_ALLOWLIST.txt` (the 41-entry ratchet). This file is the *proof* norm: given a spec, how do
you prove it, and how does a reviewer tell mechanically that you did.

---

## §0. WHAT SETTLED THE ROUTE — the evidence, first

### 0.1 The three-way question, answered

| candidate | covers reversible arithmetic | covers QFT (`H`,`Rz`) | covers measurement (`measure`,`cif`) | verdict |
|---|---|---|---|---|
| `Circ.toGate?` → `Gate` | **yes** | **no** (`GateLang.lean:1039`) | **no** (`:1039`) | **helper + proved projection** |
| `Circ.toBaseCom` → `BaseCom` | yes | yes | yes | **★ CANONICAL** |
| `Circ.elab` → `List Instr` | yes (as data) | yes (as data) | yes (as data) | **DELETE — zero consumers** |

`Circ.toGate?` returns `none` on `.H`, `.Rz`, `.measure`, `.cif`, `.call`, `.prim`, `.inv`
(`FormalRV/Shor/Program/GateLang.lean:1039-1040`). It **cannot express the QFT and cannot express a
measurement**, so by the brief's own acceptance test it is not the canonical lowering. That is not a
demotion of `Ex2_AdderCorrect.lean` — see §0.2.

`Circ.toBaseCom` (`FormalRV/Shor/Program/GateLangLower.lean:64`) has an arm for every constructor
except three, and refuses exactly those three (`.call` :148, `.inv` :149, `.prim` :151). It is the
only lowering in the tree that reaches all three targets.

### 0.2 `toGate?` is not a rival — it is a helper AND a bridged projection

Two independent facts, both shipped:

1. **`toBaseCom` calls `toGate?`.** `GateLangLower.lean:113`, inside the general `.ctrl` arm:
   `match b.toGate? env aenv with … some (Com.embedU (Gate.toUCom dim (gateShift off g')))`.
   The allowlist already tags it `CANONICAL-HELPER` for this reason.

2. **★ THE BRIDGE ALREADY EXISTS AND IS PROVED.** The earlier claim that `Gate`-level results were
   stranded is refuted by
   `FormalRV/Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComGateFragment.lean`:

   ```lean
   -- :533
   theorem toBaseCom_c_equiv_embedU_toGate (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) :
       ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
         c.toGate? env aenv = some g →
         BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
           (Com.embedU (Gate.toUCom dim (gateShift off g)))
   -- :708  — the same, with the `g` DERIVED rather than assumed
   theorem straightLine_collapses (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
       (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) :
       ∃ g, c.toGate? env aenv = some g ∧ BaseCom.c_equiv … …
   ```

   `straightLine` (`:168`) is `{skip, X, CX, CCX, seq, ite, forRange, forRangeH, forRangeDown}` —
   **all three loop constructors are in** (`straightLine_accepts_all_three_loops`, `:793`). That is
   exactly the fragment the Cuccaro adder lives in. So `Ex2_AdderCorrect`'s arithmetic reaches the
   canonical rail as a *channel equality* without being re-proved.

3. **…and from `Gate` the matrix statement is already available**:
   `Gate.toUCom` (`FormalRV/Core/GateToUComDef.lean:29`) and
   `uc_eval_toUCom_acts_on_basis` (`FormalRV/Arithmetic/Correctness.lean:229`), which turns
   `Gate.applyNat g f` into `uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (applyNat g f)`
   given `Gate.WellTyped dim g` (`FormalRV/Arithmetic/GateToUCom.lean:109`).

4. **The seed identities line up, so the bridge can be strengthened to a TERM equality.**
   `comUnitary Com.cskip = some BaseUCom.SKIP` (`SignedCircBridge.lean:57`), and
   `BaseUCom.SKIP` is *definitionally* `ID 0` (`FormalRV/Core/QuantumGate.lean:138`), and
   `Gate.toUCom dim Gate.I = BaseUCom.ID 0` (`GateToUComDef.lean:30`). Combined with
   `Gate.toUCom (Gate.seq g h) = UCom.seq …` (`:34`) and `comUnitary (Com.useq a b) = UCom.seq …`,
   every fold seed and every `seq` node agrees. This is why gap **M1** (§F) is a ~40-line
   composition and not a research problem.

> **VERDICT.** One lowering: **`Circ.toBaseCom`**. `Circ.toGate?` keeps its `CANONICAL-HELPER` tag
> and gains a second, documented role: *the reversible-classical projection of the canonical
> lowering*, reached by `straightLine_collapses`. Nothing already proved on `Gate` is reproved.
> `Circ.toGate` and `Circ.toGate!` remain **LEGACY** — they are the *total* variants, and totality
> is the vacuity generator, not the `Gate` IR. ⚠ **CORRECTION 2026-08-13:** only `toGate!` was
> retirable (zero consumers; deleted). `Circ.toGate` has **174 code uses in 19 live files** — see
> the re-graded §E.

### 0.3 `Circ.elab` — ✅ DELETED 2026-08-13. It had zero consumers. (Analysis below stands.)

`Circ.elab : Nat → VarEnv → ArrEnv → Circ → Option (List Instr)`
(`FormalRV/Shor/Program/Elaborate.lean:256`) was reported as having five consumers. **It has none.**

* No file imports `FormalRV.Shor.Program.Elaborate`. It is **untracked in git** and outside
  `defaultTargets` (`lakefile.toml` declares `lean_lib FormalRV` with no globs, so `lake build`
  builds `FormalRV.lean`'s closure only, and `FormalRV.lean` never imports it).
* The four suspected consumers are a **name collision on `elab`**: `PPMSym.elab`
  (`Descent/Parametric.lean:86`, used in `Descent/ParametricDenote.lean`,
  `Contract/Instances/CompilerIR.lean`) and `LSym.elab` (`Audit/CainXu2026/CainXuPPMSym.lean:77`).
  Neither mentions `Circ.elab`.
* It has **one** theorem (`elab_H_band`, `:333`) and **zero** theorems relating it to
  `Circ.instantiate`, `Circ.toBaseCom` or `Circ.toGate?`. It is semantically unanchored, and since
  nothing imports it, nothing can anchor it.

**Answer to Q1 (does anything require the flat `List Instr`?).** Not for `Circ.elab`. Every arm is a
free-monoid operation (`++` for `.seq`, `List.flatten` for the loops, `List.map (Instr.shiftQ _)` for
`.embed`, `::` for the `cifOn`/`ctrlOn` markers) — no `length`, no indexing, no `zip`, no schedule
pairing. A structural `Circ` fold reproduces all of them. The one list-specific arm,
`.inv ↦ optAll (l.reverse.map Instr.rev?)` (`:291`), is the **cause** of `Instr.rev?`'s refusal of
`cifOn`/`ctrlOn` — the file's own docstring (`:233-234`) says a scoped IR would not need it. Flatness
there is a defect the encoding introduces, not a requirement it serves.

**Answer to Q3 (which `Instr` survives).** **`GidneyWeld.Instr`** (`GidneyWeld.lean:59`).
`Elaborate.Instr` (`:41`) dies with `Circ.elab`. The two differ in exactly one constructor arity —
`meas (q c : Nat)` vs `meas (q : Nat)` — and they would *collide* if Elaborate ever entered
GidneyWeld's import closure, since Elaborate puts its `Instr` in the `GateLang` namespace that
`GidneyWeld.lean:50` opens.

`GidneyWeld.Instr`/`flatC` survive because they are a **weld harness, not a proof rail**: ~40 live
call sites across four modules in the root build closure (`GidneyWeld.lean`, `GE2021Paper.lean`,
`Gidney2025Paper.lean`, `Gidney2025Direct.lean`), and they *do* need flatness —
`GidneyWeld.cmp:191` uses `a.length`/`b.length`/`a[i]?`, `Gidney2025Direct.xzOn:3605` uses
`l.zip (Instr.X 0 :: l)`. Their four allowlist entries stay `LEGACY` and stay out of the proof path.

⚠ Deleting `Elaborate.lean` also deletes `Circ.measSlots` (`:111`), `Circ.cifRecoheres` (`:176`) and
`Circ.cifSlotSafe` (`:198`), which have zero theorems and only `#guard`s. If `measSlots` is wanted,
restate it in `GateLang.lean` — `GateLang.lean:789` promises the name in prose already.

### 0.4 Corrections of record — five claims in circulation that are false

1. **"`Ex3_MeasUncompute` uses `nd_eval`, a forbidden legacy rail, 22 sites." — FALSE.**
   `nd_eval : BaseCom dim → StateVec dim → StateVec dim → Prop` (`FormalRV/Core/NDSem.lean:49`).
   It takes a **`BaseCom`**, not a `Circ`. It is a *target* semantics, in exactly the same class as
   `c_eval` and `uc_eval`, and `NORM.md` §1 puts the target's own semantics on the path by name. It
   is absent from the allowlist because the checker is right not to flag it. **`Ex3` is on-path.**
   (The residual concern is real but different and much smaller: the target now has *three*
   semantics — `c_eval`, `uc_eval`, `nd_eval` — with a bridge only between the first two
   (`c_eval_of_comUnitary`). Gap **M8**.)

2. **"There is no `Com → BaseUCom` extractor" (`NORM.md` §3). — STALE.**
   There were two, and `FormalRV/QParam/Unitary.lean:174` (`comUnitary_eq_some_iff`) proves they are
   one function on one fragment. `NORM.md` §3's warning paragraph must be deleted.

3. **"42 allowlisted rails." — It is 41.** `python scripts/checks/check_semantics_rails.py` today:
   `2273 modules, 500 in the Circ closure, 41 rails detected, 41 allowlisted`, **EXIT=0**.
   Breakdown: 2 `CANONICAL`, 1 `CANONICAL-HELPER`, 38 `LEGACY`. `ALLOWLIST_BUDGET` is still 42, so
   there is one slot of headroom that should be closed to 41.

4. **"`isGround` is used in zero modules." — No longer true**, but the point stands:
   `Unitary.lean:362` (`circUnitary?_default_fuel_grounds`) states it as a *conclusion*. It is used
   as a **guard** nowhere. §B fixes that.

5. **`Circ.toBaseCom!` was deleted today** (tombstone at `GateLangLower.lean:153-168`, default was
   `.getD Com.cskip`). Roughly twenty modules' docstrings still name it (e.g.
   `GE2021/Fold/Channel.lean:29`, `GE2021/Seam/ProgramLowers.lean:24`,
   `GE2021/IdealQFT/Semantics.lean:28,381`). Those references are now stale.

---

## §A. THE PATH

```
   Circ  (parametric source)
     │
     │  ❶ ELABORATE   FormalRV.QParam.elabAt genv aenv fuel env c            Lang/Elab.lean:91
     │                (definitionally Circ.instantiate, GateLang.lean:1203)
     │                Circ → Circ.  Structure only: no state, no matrix, no probability.
     │     rules      Lang/Elab.lean — 49 theorems, all #verify_clean
     │     justify    elab_seq :144 · elab_call :200 · elab_forRange/H/Down :239/:245/:251
     │                elab_ite_true/false :178/:182 · elab_inv :189 · elab_fuel_zero :101
     │
     │  ❷ GROUNDNESS GUARD   FormalRV.QParam.isGround                         Lang/Elab.lean:329
     │     justify    ground_of_elab :524   — elaboration REACHES the form (call-free, fuel ≥ depth)
     │                elab_id_of_ground :401 — the form is a FIXED POINT at every fuel
     │                elab_saturates :627   — fuel above `depth` is a no-op (call-free)
     ▼
   Circ  (ground: every index a `.lit`; no call / ite / forRange* / inv)
     │
     │  ❸ LOWER      Circ.toBaseCom aenv dim env off               GateLangLower.lean:64
     │                THE single lowering. Covers H, Rz, measure, cif. `noncomputable`
     │                (the target IR carries `Real.pi`). Refuses .call/.inv/.prim.
     │     justify    lowerReady_sound       CircBaseComBridge.lean:409  (totality from syntax)
     │                instantiated_program_lowers  CircBaseComBridge.lean:886
     │                cif_toBaseCom_isSome   CircBaseComBridge.lean:396
     │                toGate?_congr / toBaseCom congr   CircBaseComCongr.lean:62 ff.
     ▼
   BaseCom dim
     │
     ├─❹u UNITARY FRAGMENT   comUnitary                    SignedCircBridge.lean:46
     │      re-exported as FormalRV.QParam.comUnitary        Lang/Unitary.lean:132
     │      justify  comUnitary_eq_some_iff  Lang/Unitary.lean:174   (= flattenU on measFreeB)
     │               comUnitary_isSome_iff   Lang/Unitary.lean:216
     │               measFreeB_toBaseCom     Lang/Unitary.lean:471   (syntax ⇒ measurement-free)
     │      ▼  BaseUCom dim ──uc_eval──► matrix
     │      justify  c_eval_of_comUnitary    SignedCircBridge.lean:67  (channel = conjugation)
     │               c_eval_pure_of_comUnitary  Lang/Unitary.lean:252  (kets, ∀ v)
     │               c_eval_pureOf_label        Lang/Unitary.lean:271  (basis in, basis out)
     │
     ├─❹d DENSITY (whole language)   c_eval                Core/DensitySem.lean
     │
     └─❹n BRANCH-WISE (measured)     nd_eval               Core/NDSem.lean:49
            — a relation, not a function; one constructor per measurement branch.
```

### The one-call entry points

```lean
-- ★ CORRECTNESS, unitary fragment.  Lang/Unitary.lean:295.  elab ⨟ toBaseCom ⨟ comUnitary.
noncomputable def circUnitary? (dim : Nat) (c : Circ)
    (env : VarEnv := []) (off : Nat := 0) (genv : GadgetEnv := []) (aenv : ArrEnv := [])
    (fuel : Nat := depth c) : Option (BaseUCom dim)

-- ★ RESOURCE.  Lang/Unitary.lean:700.  Fuel default is 0 — DELIBERATELY the opposite (see §D).
def circCostSym? (c : Circ) (env : VarEnv := []) (genv : GadgetEnv := []) (aenv : ArrEnv := [])
    (fuel : Nat := 0) : Option CostExpr
```

`circUnitary?_eq` (`:302`) is `rfl`: the entry point *is* the composition, not a new meaning. That is
why it sits in the allowlist as `CANONICAL` rather than as a seventeenth rail.

### Order — what is and is not load-bearing

`NORM.md` §1 says "`lower ∘ elab`, never `lower` alone". That is right for **`.call` / `.inv` /
`.prim` only**. `toBaseCom` performs its own loop unrolling (`:126-147`) and its own `.ite`
resolution (`:120`), so a surviving `forRange`/`ite`/non-literal index does **not** make the lowering
wrong *at the same environment* — it makes it silently *re-do* elaboration. That is exactly why the
groundness guard ❷ is needed for a different reason than people assume; see §B.

---

## §B. THE LAYER-1 ENTRY POINT — verdict on `elabG` (coordinator's Q2)

**VERDICT: YES, `isGround` belongs on the canonical path, as an `Option`-returning WRAPPER. NO, do
not make `Circ.instantiate` partial.**

```lean
/-- ★ THE CANONICAL LAYER-1 ENTRY POINT.  `some` iff elaboration actually FINISHED. -/
def elabG (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (c : Circ) : Option Circ :=
  let c' := elabAt genv aenv fuel env c
  if isGround c' then some c' else none
```

### Why a wrapper and not a change to `instantiate`

* `Circ.instantiate` appears in **104 files**. `elabAt` is definitionally it, so adopting the
  canonical Layer-1 *name* costs nothing; changing its *type* costs all 104.
* `elabG`'s result type is `Circ`, so the rails checker (rule A, semantic result heads) does not fire
  and the allowlist does **not grow**. Verified against the checker's tuning notes (`NORM.md` §6).
* Every hypothesis `elabG` needs is already proved: `ground_of_elab` gives
  `elabG genv aenv n env c = some (elabAt genv aenv n env c)` for `c.hasCall = false`, `depth c ≤ n`.

### What it actually buys — and what it does NOT

It does **not** primarily buy fuel-starvation detection, and saying so would be overclaiming.
`toBaseCom` already refuses `.call`/`.inv`/`.prim` — the exact three residues that matter — and
`toBaseCom!` (the wrapper that turned that refusal into a theorem about the identity) was deleted
today. What `elabG` buys is three things the guard set cannot give:

1. **★ ENVIRONMENT INDEPENDENCE — the load-bearing one.** A ground circuit's indices are all `.lit`,
   so `GExpr.eval` ignores both environments. Therefore (gap **M2**)

   ```lean
   theorem toBaseCom_env_irrelevant_of_isGround {dim : Nat} (aenv : ArrEnv) (c : Circ)
       (h : isGround c = true) (env₁ env₂ : VarEnv) (off : Nat) :
       c.toBaseCom aenv dim env₁ off = c.toBaseCom aenv dim env₂ off
   ```

   Without it, "elaborate in `env₁`, lower in `env₂`" is a silent-wrong-answer hole that nothing in
   the tree closes. With it, the elaborate *is* the program.

2. **It makes the Layer-1 obligation falsifiable.** `elabAt genv aenv 0 env p = p` is a true Layer-1
   theorem that says nothing (`elab_fuel_zero`, `:101`). `elabG genv aenv 0 env p = some p` is
   satisfiable only when `p` was already ground. The `Option` is the difference between an equation
   and a claim.

3. **It strictly dominates the adapter guard set on the residue axis.** The guard
   `lowerReady c && !c.hasCall && c.classicalOK` (`IdealQFT/Semantics.lean:253`) is **provably blind**
   to under-elaboration, and the witnesses are minimal:

   | witness | `sane` | `isGround` | what happens |
   |---|---|---|---|
   | `Circ.X (GExpr.var "q")` | `true` | `false` | unbound `var` evaluates to **wire 0** (`GateLang.lean:56`); the stage silently aliases |
   | `Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))` | `true` | `false` | with `n` unbound, `hi.eval = 0`, fold over `[]` ⇒ `some Com.cskip` — **the guard passes and the channel is the identity** |
   | `Circ.ite (GPred.isZero (.var "n")) (Circ.X (.lit 0)) Circ.skip` | `true` | `false` | branch resolved at lowering time on an unbound parameter |

   `lowerReady`'s loop arms recurse straight through (`CircBaseComBridge.lean:375`), `hasCall` and
   `classicalOK` likewise, and **no arm of any of the three ever inspects a `GExpr`** except
   `classicalOK`'s `.measure q c => q == c`, which is satisfied by `.var "x" == .var "x"`.
   `isGround`'s refusal set is exactly the gap set: `{forRange, forRangeH, forRangeDown, ite,
   non-literal index}`, plus `call`/`inv`.

**The concrete change to make.** Strengthen the adapter guard to

```lean
def sane (c : Circ) : Bool :=
  lowerReady c && !c.hasCall && c.classicalOK && FormalRV.QParam.isGround c
```

Layering permits it: `Lang/Elab.lean` imports only `GateLang` + `ProofGate`, so there is no cycle
with the adapter column. The eight per-stage `rfl`s at `IdealQFT/Semantics.lean:291-307` extend at
the same cost — `isGround` is one extra structural traversal.

⚠ One honest asymmetry: `isGround` **accepts** `.prim` with literal args (`Elab.lean:337`), where the
guard set refuses it twice over. So the strengthened conjunction is the right object; neither
conjunct subsumes the other.

---

## §C. THE TEMPLATE

Copy this. The section numbering, the ordering, and the lemma names are the norm. The `W/S/A/R/N`
tags refer to `SPEC_NORM.md`; every spec obligation must appear, `none` being a legitimate value.

```lean
/-
  FormalRV.QParam.<Ex>_<Gadget> — <one line>.
  SPEC: SPECS.md §<id>, quoted not restated.
  PATH: Circ --[elabAt]--> Circ (ground) --[isGround]--> --[toBaseCom]--> BaseCom --[comUnitary|nd_eval]-->
  Kernel-clean: no sorry / decide / native_decide / new axiom.  #verify_clean on every deliverable.
-/
import FormalRV.QParam.Unitary          -- brings Elab + GateLangLower + CostSym + the extractor
import FormalRV.Verifier.ProofGate

set_option autoImplicit false          -- MANDATORY: an auto-bound implicit is a vacuity hazard
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.<Ex>

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Framework

/-! ## §0. THE PROGRAM, and the hypothesis on the caller's gadget library.
    Never `genv.find nm = some ⟨…⟩`: `GadgetDef` carries `doc : String`, so record equality is
    sensitive to PROSE.  Use the `Defines` shape (Ex2_Adder.lean:158) — params and body only. -/

def prog (n q : Nat) : Circ := .call "<gadget>" [.lit n, .lit q]

def Defines (genv : GadgetEnv) (nm : String) (ps : List String) (bd : Circ) : Prop :=
  ∃ d, genv.find nm = some d ∧ d.params = ps ∧ d.body = bd

structure IsEnv (genv : GadgetEnv) : Prop where
  <one Defines field per gadget the program calls>

/-- **NON-VACUITY OF THE HYPOTHESIS — write this BEFORE anything that assumes it.** -/
theorem isEnv_witness : IsEnv myGadgets := { … := ⟨_, rfl, rfl, rfl⟩, … }

variable (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)

/-! ## §1. LAYER 1 — STRUCTURE.  Every statement here has type `Circ = Circ`.
    It must be IMPOSSIBLE to state a quantum fact with anything in §1: nothing here mentions `dim`.
    Fuel is written as a SHAPE (`f + k`), never derived from `depth` — `depth` cannot see `genv`
    (Ex2_Adder.depth_underestimates_fuel_silently). -/

theorem elab_prog (h : IsEnv genv) (n q : Nat) :
    elabAt genv aenv (f + <k>) env (prog n q) = <the unrolled ground shape> := by
  show elabAt genv aenv ((f + <k-1>) + 1) env _ = _
  rw [elab_call_of_Defines genv aenv env (f + <k-1>) h.<field>]
  rw [elab_seq, elab_forRangeH, …]        -- Lang/Elab.lean, one rule per constructor
  -- loops: induct with unrollAsc_succ / unrollHead_succ / downFrom_peel

/-- **GROUNDNESS — the Layer-1 postcondition.  `some` means elaboration FINISHED.** -/
theorem prog_elabG (h : IsEnv genv) (n q : Nat) :
    elabG genv aenv (f + <k>) env (prog n q) = some <the unrolled ground shape> := by
  rw [elabG, elab_prog genv aenv env f h]; rfl

/-! ## §2. LAYER 2 — STATE.  NO `Circ` APPEARS.  §2 must still typecheck if `Circ` did not exist.
    Do NOT re-prove arithmetic here: reuse the repo's `Gate` / `BaseUCom` column and cite it. -/

theorem action (…) : uc_eval <the unitary> * f_to_vec dim f = f_to_vec dim f' := …

/-! ## §3. THE BRIDGE — one theorem, and it is the ONLY place §1 is consumed. -/

theorem prog_lowers (h : IsEnv genv) (n q : Nat) (dim off : Nat) :
    circUnitary? dim (prog n q) env off genv aenv (f + <k>) = some <the unitary> := by
  rw [circUnitary?_eq, elab_prog genv aenv env f h]
  -- discharge the lowering with `rfl`, or with circUnitary?_isSome_of_source when the
  -- program is in `unitaryFrag` and the gadget library is too.

/-! ## §4. THE COMPOSITION — §1 ∘ §3 ∘ §2.  Thin by construction; that thinness is the deliverable.
    Tag each theorem with its spec obligation. -/

/-- **S.** -/ theorem prog_S (h : IsEnv genv) … := by rw [prog_lowers …]; exact action …
/-- **A.** -/ theorem prog_A (h : IsEnv genv) … := …        -- ancilla back to |0⟩; NEVER folded into S
/-- **W.** -/ theorem prog_W … := …                          -- the preconditions, as hypotheses

/-! ## §5. RESOURCE — an INDEPENDENT path.  Shares only §1.  Nothing here mentions a state. -/

/-- **R_count.** -/
theorem prog_R_count (n q : Nat) :
    circCostSym? (prog n q) env genv aenv <fuel> = some <CostExpr, loop index still BOUND> := rfl
/-- …and it agrees with the concrete walk at EVERY environment. -/
theorem prog_R_sound … := circCostSym?_sound (prog n q) env genv aenv <fuel> _ prog_R_count …

/-! ## §6. NON-VACUITY AND ATTRIBUTABLE NEGATIVE CONTROLS.
    Each control fixes a SINGLE deviation and shows the claim BREAKS.  Closed terms are permitted
    HERE and only here — a refutation is allowed one witness. -/

/-- **N.** moves: … -/ theorem prog_N_moves … := …
/-- **N.** false at: … -/ theorem prog_N_false_at … := by intro hEq; injection …; …
/-- the hypothesis is not unsatisfiable -/ theorem prog_hyps_inhabited … := …
/-- the guard really constrains -/ theorem not_isEnv_nil : ¬ IsEnv [] := …

end FormalRV.QParam.<Ex>

#verify_clean FormalRV.QParam.<Ex>.<every deliverable, one line each>
```

### Where the template came from

* §0's `Defines` / `IsEnv` / inhabitation witness — `Ex2_Adder.lean:158-180`, and the docstring at
  `:146` records the build cycle lost to `doc`-sensitive record equality.
* §1's fuel-shape discipline and the loop peels — `Lang/Elab.lean:257-298`,
  `Ex2_Adder.downFrom_peel:81` (the descending-loop outer peel the core was missing).
* §1/§2 physical separation — `Ex1_ParallelH.lean` header, which states the invariant as
  *"§4 would still typecheck if `Circ` did not exist"*.
* §4's thinness — `Ex2_AdderCorrect.lean`: eight theorems, each one `rw` by the Layer-1 equation
  followed by a library fact. **That thinness is the deliverable.**
* §6's attributable controls — `Ex2_Adder.lean:406-486` (five, each aimed at one way to be wrong).
* The `#verify_clean` gate — `FormalRV/Verifier/ProofGate.lean:27`; accepts only
  `propext`/`Classical.choice`/`Quot.sound`, hard build error otherwise.

---

## §D. THE RESOURCE PATH

Correctness and resource are **independent below `elab`** and share only elaboration. They also have
**opposite fuel defaults**, which is the one place a reader trips.

| concern | canonical function | entry point | soundness |
|---|---|---|---|
| symbolic count | `Circ.costSymN` `CostSym.lean:105` | `Lang.circCostSym?` `Unitary.lean:700` | `costSymN_sound` `CostSym.lean:158`; `circCostSym?_sound` `Unitary.lean:714` |
| concrete count | `Circ.costN?` / `Circ.cost?` | `Lang.circCost?` `Unitary.lean:721` | `circCost?_eq_cost?` `Unitary.lean:726` |
| wires / footprint | `Circ.wires`, `Circ.writeWires` | — | `WiresFootprint.lean` (33 decls) |
| **depth** | **does not exist** | — | **PATH GAP — M7** |

**Fuel: 0, not `depth c`.** `Circ.costSymN` already walks loops symbolically (`CostExpr.sum` /
`sumDown` bind the index), so it is stated at the **parametric** term. Elaborating first would unroll
the loop at a concrete trip count and destroy the parametricity an R-spec is made of. At fuel `0`,
`elabAt` is the identity (`elab_fuel_zero`), so the default means "do not elaborate". Raise it only
to inline a `.call`, which `costSymN` refuses (`CostSym.lean:118-119`) — and the refusal is proved
(`circCostSym?_call_eq_none`, `Unitary.lean:837`), so a cost of `0` can never be reported for a
gadget whose body was never inlined.

**Wires: state everything on `Circ.instantiate`, never on the raw term.** `Circ.wires` has **no
`.call` arm** (`Circ.wires_call_is_empty`, `WiresFootprint.lean:399`), so on an un-instantiated leaf
it reports `[]` — every coverage claim is then false and every confinement claim vacuously true.
That is the trap the whole calculus is built around. Use the membership `iff`s
(`mem_wires_instantiate_forRange_iff` `:230`, `_forRangeDown_iff` `:268`,
`mem_wires_instantiate_seq_left/_right` `:290/:296`, `mem_wires_instantiate_call` `:303`,
`mem_wires_instantiate_embed` `:313`) and their negative duals (`:345-378`). They peel a deep program
to the one leaf that touches the wire; the GE2021 stage-4 16800-entry list does not have to be
computed. Non-vacuity controls: `control_forRange_touches_twelve` `:404` /
`control_forRange_misses_thirteen` `:413`.

**Depth is a genuine gap, not an omission.** `Cost` is a five-field tally (`t`, `toff`, `cliff`,
`rot`, `meas`) with no layering, and there is no `Circ → layers` function in the tree. A depth entry
point cannot be a wrapper over `costSymN`: it needs a schedule, and a schedule needs `Circ.wires` per
node plus a disjointness/`Nodup` rule. `WiresFootprint` supplies the wire side; the layering does
not exist. ⚠ `SPEC_NORM.md` §4 makes depth mandatory in every `R` line, so **every R-spec in the tree
is currently incomplete on its depth clause**.

---

## §E. WHAT THE PATH RETIRES

⚠ **EXECUTED / RE-GRADED 2026-08-13.** Now: **39** allowlist entries, checker EXIT=0,
`ALLOWLIST_BUDGET = 39` (budget lowered to the exact count — the free slot is gone, so a new rail
is a violation the moment it is written). Tier 0 and half of Tier 1 landed; the OTHER half was
**refuted by a comment-stripped census** and is re-graded below. Retirement counts in this file
were produced by a grep that could not tell a docstring from code; the census script is
`scratchpad/refcheck.py` (strips `--` and nested `/- -/`, preserves line numbers).

### TIER 0 — ✅ DONE (1 entry, −1)

| entry | outcome |
|---|---|
| `Elaborate::Circ.elab` | ✅ **DELETED** 2026-08-13, with `Elaborate.Instr`, `Instr.operands/shiftQ/rev?`, `optAll`, `elab_H_band` and its §5.1/§5.2 guards. `elab_H_band` is superseded by `Ex1_ParallelH` (same ∀-base band statement, and it REACHES A STATE: `hBandCom_makes_uniform`). ⚠ The file was **NOT** deleted: `Circ.measSlots` and `Circ.cifSlotSafe` (the `cif`-re-coherence guard, with positive AND negative controls) live there, return `List Nat`/`Bool`, are not rails, and were not licensed. `Elaborate.lean` is now `git add`-ed and **imported from `FormalRV.lean`**, so its 12 `#guard`s run in CI for the first time. |

### TIER 1 — ⚠ ONE DONE, THREE REFUTED (was "4 entries, small migration")

| entry | re-graded verdict (census 2026-08-13) |
|---|---|
| `GateLang::Circ.toGate!` | ✅ **DELETED**, −1. Census found **1** hit repo-wide: its own definition. "6 files" was doc-comment noise. |
| `GateLang::Circ.toGate` | ❌ **REFUTED — NOT retirable, and the count was wrong.** **174 CODE uses in 19 live files**, not "28 files" of prose: `CircGateBridge.applyNat_eq_toGate` (28), `ProgramAdapters/Equiv` (48), `Descent/CtrlElim` (44), `GE2021/QROM/LeafBridge` (12), the Coset/Runway/Adder anchors, `LibraryAnchor`, `SpecTransplant`, `Descent/OracleFaithful`. This is a **migration**, not a deletion — and `Ex4_CtrlInvEmbed` §A.1's five refutation theorems must therefore SURVIVE, since they refute a rail that is still live. |
| `DenoteU::denoteU` | ❌ **REFUTED — `circUnitary?` does NOT cover it.** `denoteU` is not a plain `Circ → BaseUCom` extractor: it is the Shor-skeleton reading (`matchShorProgram` / `splitMeasure` / Born sum) that the **vanilla capstone chain runs on**. Deleting it breaks `VanillaFactoring.denoteFactorU` → `shorProgram_factors_N` (★ "the FROZEN PROGRAM factors N"), `VanillaRelaxed.shorProgram_succeedsU_relaxed` / `shorProgram_succeeds_at_15` (★ the odd-modulus canary), and `VanillaManifest.vanillaManifest_holds` / `_witness` — all `#verify_clean`-gated. |
| `DenoteU::denoteProbU` | ❌ **REFUTED — same chain.** 59 code hits in 4 files; 3 of them outside `DenoteU.lean`. What `circUnitary?` retires is the *missing `Com → BaseUCom` extractor* that was `denoteU`'s excuse for existing — not `denoteU`'s Shor-specific scoring. The honest replacement is: restate the vanilla capstones on `circUnitary?`, THEN delete. That work is not done. |

### TIER 2 — retirable by MERGE, blocked on a named lemma or a named decision (11 entries)

`Circ.applyNat`, `Circ.denote`, `Circ.runAt`, `Circ.runOn`, `Circ.runOn?`, `Circ.runOnC`, `dSem`,
`dSemR`, `toEGate`, `toBaseComFF`, `forRangeChannel`.

* `applyNat` (79 files) is subsumed by `straightLine_collapses` + `uc_eval_toUCom_acts_on_basis`.
  Large but mechanical.
* ⚠ **The `runAt` family is BLOCKED on a design decision, not on a proof.** `runAt` does **not**
  shift a classical slot under `.embed`; `toBaseCom` **does** — same program, slot **2** vs address
  **7**, proved in `FormalRV/Shor/ProgramAdapters/SignedSlotConvention.lean`
  (`the_two_rails_name_the_same_conditional_differently:89`,
  `the_frozen_program_is_in_the_hazard_zone:117` — the frozen program has four non-zero embeds).
  `Ex4_CtrlInvEmbed` §C.4-§C.6 adjudicates: **shift both; `runAt` is the wrong one.** Until that
  adjudication is executed in code, retiring `runAt` moves a proved divergence rather than closing
  it.
* `dSem`/`dSemR`/`toEGate`/`toBaseComFF` are the measured/record column; they need gap **M8** (a
  measured one-call entry point) before there is anywhere for them to go.

### TIER 3 — the path CANNOT retire these (22 entries)

| group | entries | why not |
|---|---|---|
| PPM / lattice surgery | 13 (`toPPM?`, `toPPMI?`, `toPPMH?`, `toPPMNE?`, `lower`, `lowerPooled`, `oldRoute`, `newRoute`, `rots?`, `rotsI?`, `rotsH?`, `toPPMSym`, `toPPMSymN`) | owner: *"we only care about LOGIC level semantics, not lowering to PPM"*. Different concern; listed so they cannot grow. |
| other program IRs | 2 (`lowerCirc`, `circuitToCainXuLProg`) | system / qLDPC layers, below the logic level. |
| weld harnesses | 4 (`flatC`, `ours`, `oursG`, `oursP`) | ~40 live call sites in four root-closure modules, and they genuinely need flatness (`length`, `[i]?`, `zip`). Keep as a **test** column, never a proof rail. |
| probability rails | 3 (`denoteShorProgram`, `denoteFactorU`, `progOutcomeDist`) | `progOutcomeDist` is already built ON `toBaseCom` and is closest to canonical; the other two are syntactic-skeleton matchers that would need their own specs first. |

**Net: 38 LEGACY → 22 achievable floor**, of which 1 is free today, 4 are cheap, and 11 are a real
programme with one blocking adjudication.

---

## §F. THE CONFORMANCE CHECKLIST

Mechanical. A reviewer runs these; no judgement required.

**Automatic (already wired into CI):**

- [ ] `python scripts/checks/check_semantics_rails.py` exits **0**. It fails the build on any new
      `Circ → semantics` function, on a structure field of that shape, and on an untyped alias.
- [ ] `#verify_clean` on **every** deliverable, at the bottom of the file. No `sorry`, no project
      `axiom`, no `sorryAx` in the transitive closure.

**Greppable, per file:**

- [ ] `set_option autoImplicit false` **and** `set_option relaxedAutoImplicit false` at the top.
      Non-negotiable: a mistyped identifier in a theorem statement otherwise becomes a fresh
      universal variable and the theorem says nothing.
- [ ] `grep -E 'decide|native_decide'` returns nothing outside `§6` negative controls. (A `decide`
      in a real theorem is a rule violation in this repo; `Shipped.lean` is the recorded offender.)
- [ ] `grep -E 'toGate!|toBaseCom!|\.getD (Com\.cskip|Gate\.I|\.I)'` returns **nothing**. Every
      total-lowering wrapper is a vacuity generator; `toBaseCom!` is already deleted.
- [ ] `grep -E 'Circ\.denote|Circ\.applyNat|Circ\.runAt|Circ\.runOn|dSem|toEGate|denoteU|Circ\.elab'`
      returns nothing. These are TIER 1–2 legacy rails.
- [ ] `nd_eval` **is allowed** — it takes a `BaseCom`, not a `Circ` (§0.4.1).

**Structural, per proof:**

- [ ] **Layer separation is physical.** Delete the Layer-2 section: Layer 1 still compiles. Delete
      `Circ` from the imports: Layer 2 still typechecks. If either fails, the layers are mixed.
- [ ] **∀-parametric.** No numeral appears in a headline statement where a parameter belongs. The
      loop bound is an abstract `Nat`; the proof is a loop rule plus an induction, never a `rfl` at
      a size. (Closed terms are permitted **only** in `§6`.)
- [ ] **Fuel is a SHAPE (`f + k`), not a numeral and not `depth c`,** whenever the program contains a
      `.call`. `depth` cannot see the gadget environment and under-reports by a factor of eight on
      the shipped adder (`Ex2_Adder.depth_underestimates_fuel_silently:467`).
- [ ] **Groundness is asserted, not assumed.** The Layer-1 deliverable is an `elabG … = some _`, or
      `isGround (elabAt …) = true` is proved separately. `lowerReady && !hasCall && classicalOK`
      does **not** count (§B).
- [ ] **The lowering is `= some C`, never `.isSome`, never a `getD`.** `isSome` does not name the
      lowered command and so cannot be consumed.
- [ ] **The hypothesis bundle is inhabited**, at abstract parameters, before anything assumes it —
      and the guard is shown to *reject* something (`¬ IsEnv []`).
- [ ] **`N` has a named FALSE configuration.** Not "the theorem is true"; a configuration where it
      fails. A spec with no falsifying configuration is content-free.
- [ ] **`A` is present and separate.** Never folded into `S`. If nothing is borrowed, the line reads
      `A: none borrowed` — explicitly. No value proof detects `A`'s failure.
- [ ] **Negative controls are ATTRIBUTABLE.** Each fixes exactly one deviation. A control that
      changes two things attributes to neither.
- [ ] **Nothing already proved is re-proved.** If the gadget's arithmetic exists on `Gate`, it is
      reached by `straightLine_collapses`, not restated.

---

## §G. THE GAP LIST — what the one path still cannot do

Each item is a *lemma*, with a signature, not a research direction.

**M1 — `Gate` → the one-call entry point, at TERM level.** `straightLine_collapses` gives a
`c_equiv`; the entry point wants an equation. All the seed identities line up (§0.2.4), so this is
the ~40-line composition.

```lean
theorem circUnitary?_of_toGate? {dim : Nat} (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (g : Gate)
    (hfrag : straightLine (elabAt genv aenv fuel env c) = true)
    (hg    : (elabAt genv aenv fuel env c).toGate? env aenv = some g) :
    circUnitary? dim c env off genv aenv fuel = some (Gate.toUCom dim (gateShift off g))
```

**M2 — groundness ⇒ the lowering does not read the environment.** §B.1. The lemma that makes "the
elaborate is the program" true.

```lean
theorem toBaseCom_env_irrelevant_of_isGround {dim : Nat} (aenv : ArrEnv) (c : Circ)
    (h : isGround c = true) (env₁ env₂ : VarEnv) (off : Nat) :
    c.toBaseCom aenv dim env₁ off = c.toBaseCom aenv dim env₂ off
```

**M3 — the Layer-1 entry point itself.** `elabG` (§B) plus

```lean
theorem elabG_eq_some (genv aenv) (c : Circ) (hc : c.hasCall = false) (n : Nat) (hn : depth c ≤ n)
    (env : VarEnv) : elabG genv aenv n env c = some (elabAt genv aenv n env c)
theorem elabG_isSome_iff (genv aenv fuel env c) :
    (elabG genv aenv fuel env c).isSome = isGround (elabAt genv aenv fuel env c)
```

**M4 — extend `straightLine` with `.embed`.** Elaboration deliberately does **not** flatten `.embed`
(`elab_embed_is_not_flattened`, `Elab.lean:160`), so every gadget written inside a register embedding
is currently outside the collapse fragment. The arm is `| .embed _ b => straightLine b`; the proof
obligation is `gateShift_gateShift : gateShift o₁ (gateShift o₂ g) = gateShift (o₁+o₂) g`, which is
**already proved** — but only in `FormalRV/QParam/ScratchD.lean:36`, a scratch file. Promote it to
`GateLang.lean` or `Core/GateToUComDef.lean` first.

**M5 — restate the collapse on the `some` form.** `toBaseCom_c_equiv_embedU_toGate` and
`straightLine_collapses` are both stated through `.getD Com.cskip`, i.e. the `toBaseCom!` idiom that
was deleted today. `straightLine_lowers` (`:448`) already proves the lowering total on the fragment,
so this is a restatement, not new mathematics — but leaving it is exactly the shape the checklist
forbids.

```lean
theorem straightLine_collapses' (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) :
    ∃ (C : BaseCom dim) (g : Gate),
      c.toBaseCom aenv dim env off = some C ∧ c.toGate? env aenv = some g
      ∧ BaseCom.c_equiv C (Com.embedU (Gate.toUCom dim (gateShift off g)))
```

**M6 — a source-level predicate implying the entry point SUCCEEDS.** `Unitary.lean` §7 names this:
`unitaryFrag` does **not** imply `toBaseCom` is total (the general `.ctrl` arm fails on a `CCX` body
because `Gate.ctrlBy` has no three-control gate; `.prim` fails outright). But `lowerReady_sound`
(`CircBaseComBridge.lean:409`) is exactly the missing half, so the fix is a conjunction:

```lean
theorem circUnitary?_isSome_of_source' {dim : Nat} (c : Circ) (env off genv aenv fuel)
    (hu : unitaryFrag c = true) (hgenv : ∀ d ∈ genv, unitaryFrag d.body = true)
    (hl : lowerReady (elabAt genv aenv fuel env c) = true) :
    (circUnitary? dim c env off genv aenv fuel).isSome = true
```
⚠ `lowerReady`'s `.ctrl` arm admits only `.Rz` bodies (`ctrlRz`, `CircBaseComBridge.lean:357`), so
this covers the phase-ladder shape but not a general controlled gadget. Widening `lowerReady`'s
`.ctrl` arm to "`toGate?`-able and `ctrlBy`-able" is noted as a local change at
`CircBaseComBridge.lean:694-696`.

**M7 — DEPTH. The largest gap, and it is structural.** There is no `Circ → layers` function anywhere
in the tree, and `Cost` has no layering field. `SPEC_NORM.md` §4 makes depth mandatory in every `R`
line, so every R-spec is currently incomplete. Needs: a schedule type, `Circ.wires`-based
disjointness (`WiresFootprint` supplies the wire side), and a soundness theorem in the shape of
`costSymN_sound`. **Not** a wrapper over `costSymN`.

**M8 — the measured column has no one-call entry point.** `comUnitary` is `none` at `Com.meas` by
design — that refusal is what makes the `Option` mean something — so `circUnitary?` says nothing
about any gadget containing `.measure` or `.cif`. The measured column therefore reaches the target
and then chooses between `c_eval` and `nd_eval` by hand. Needs two things:

```lean
-- the entry point: elab ⨟ isGround ⨟ toBaseCom, stopping at BaseCom
noncomputable def circCom? (dim : Nat) (c : Circ) (env : VarEnv := []) (off : Nat := 0)
    (genv : GadgetEnv := []) (aenv : ArrEnv := []) (fuel : Nat := depth c) : Option (BaseCom dim)
-- and the missing bridge between the target's THIRD semantics and its first
theorem c_eval_of_nd_eval {dim : Nat} (C : BaseCom dim) (ψ ψ' : StateVec dim) :
    nd_eval C ψ ψ' → <the branch of c_eval C (ψ ψᴴ) that ψ' names>
```
Without `c_eval_of_nd_eval` the target has three semantics with a bridge between only two of them —
the same shape as the sixteen-semantics problem, one level down.

**M9 — `.prim` and recursive gadget environments.** `toBaseCom` refuses `.prim` (`:151`), and no
syntactic measure of `c` can bound the fuel a recursive `GadgetEnv` needs (`elab_saturates`' own
scope note; `GateLang.lean:428-433` records `unaryQROM` recursing on its address width). Both are
pre-existing, both are visible as `none` rather than as a wrong answer, and neither is closable at
the language layer — a `.prim` needs a target-side body, and a recursive library needs a measure that
lives in `genv`.

**M10 — housekeeping the path implies.** Not lemmas, but they block the ratchet:
`NORM.md` §1/§3 are stale (§0.4.2); `ALLOWLIST_BUDGET` should drop 42 → 41; ~20 docstrings name the
deleted `Circ.toBaseCom!`; `inst_seq` is duplicated between `IdealQFT/Semantics.lean:176` and
`IdealQFT/StageNestInst.lean:212`; and **nothing outside `FormalRV/QParam/` imports any `Lang` module,
while `FormalRV.lean` — the sole `defaultTarget` — imports none of them.** The canonical path is
currently an island: `lake build` does not compile it, and CI's Lean job does not cover it. Adding
`import FormalRV.QParam.Unitary` to `FormalRV.lean` is the smallest change that makes "the canonical
path is green" a statement about the shipped build.
