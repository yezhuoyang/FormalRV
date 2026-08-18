/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity
  ══════════════════════════════════════════════════════
  ⚠⚠★★★★★★ **THE GUARD `hasCall` LACKS — the runway multiply-add ACTUALLY EMITS ARITHMETIC.**

  ## The hole this file closes

  `GExpr.eval` sends an UNBOUND `.var` to `0` (`GateLang.lean:57`).  The 2026-08-13 `numWinMul`
  split gave the runway multiply-add its own window count, so
  `gMultiplyAddRwLoaded`'s body is

      forRange "k" 0 (v "numWinMul") (gc "gLaRwAtLoaded" [...])      (`GE2021Paper.lean:412`)

  and at ANY environment that predates the split — i.e. that does not bind `numWinMul` — that is a
  ZERO-TRIP loop.  `Circ.instantiate`'s `forRange` arm folds over `List.range (h - l)`
  (`GateLang.lean`), so `h = l = 0` gives `List.range 0 = []` and the fold returns `.skip`:
  **the entire modular exponentiation is deleted, silently.**

  ⚠⚠ **NO EXISTING GUARD DETECTS THIS.**  Measured here, at the shipped `idealEnvG` vs. the same
  environment with `numWinMul` removed and NOTHING else changed:

  | probe on one `gMultiplyAddRwLoaded` leaf | shipped (`numWinMul = 8`) | unbound (`numWinMul` absent) |
  |---|---|---|
  | `Circ.instantiate … .hasCall`  | `false` | `false` ← **the blind spot** |
  | AST nodes                      | `4609`  | `1` (`.skip`) |
  | `Circ.cost?`                   | `{t 1344, toff 192, cliff 1336, rot 0, meas 104}` | `{0,0,0,0,0}` |

  `hasCall = false` is the repo's standard "the program is fully lowered" certificate, and it reads
  `true`-shaped on a program that has been DELETED.  A cost tally does not help either unless it is
  compared against a POSITIVE floor — which is what §3 supplies.

  This is the `rots? = some []` vacuity shape (`Descent`, 2026) at program scale, and it was
  introduced by our own repair, so sealing it is our responsibility.

  ## What is proved, and at what altitude

  * **§1 — the vacuity shape, PARAMETRICALLY.**  Three lemmas at ABSTRACT `genv`/`aenv`/`env`/
    `v`/`lo`/`hi`/`b`: an unbound variable evaluates to `0`; a `forRange` with no trips instantiates
    to `Circ.skip`; and its `costN?` is the zero record.  No reduction of any shipped term — these
    are the general statement of the failure mode, so the guard is a CLASS, not a datum.
  * **§2 — the two environments**, differing in exactly one entry, so §3/§4 are attributable.
  * **§3 — THE POSITIVE GUARD (kernel).**  The instantiated runway multiply-add's Toffoli count is
    `192`, hence `0 < toff`.  ⚠ Stated PER-STAGE, on one `gMultiplyAddRwLoaded` leaf (4609 nodes) —
    never whole-program: the instantiated program is 30674 `Circ` nodes and no whole-program kernel
    reduction is viable (`IdealQFT/PhysInstance.lean` §2).
  * **§4 — THE ATTRIBUTABLE NEGATIVE CONTROL (kernel).**  The SAME leaf at the SAME fuel under the
    SAME `GadgetEnv` and `ArrEnv`, with `numWinMul` the only difference, has `toff = 0` — so §3 is
    FALSE at an unbound environment, which is what makes it a guard rather than a restatement.
    §4 also pins `hasCall = false` on BOTH sides, i.e. records the blindness as a theorem.

  ## ⚠ SCOPE — what this file does NOT prove

  It does not prove the multiply-add CORRECT, and it does not price stage 4.  `0 < toff` is a
  NON-VACUITY floor: it says the arithmetic is present.  Coverage of the multiplicand is the
  separate covering invariant (`GE2021Paper.lean:1373-1388` at `fullEnvG`;
  `Seam/MatchedEnvLayout` §5c as theorems at `matchedEnvG`).

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every declaration.  `#eval` output is reported in a SEPARATE column (§5) and proves nothing.
-/
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity

set_option autoImplicit false

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv idealEnvG)

/-! ## §1. ⚠★★★★★★ THE VACUITY SHAPE, PARAMETRICALLY.

Nothing in this section mentions GE2021.  These are the three steps by which a MISSING BINDING
becomes an EMPTY CIRCUIT, each stated at abstract parameters — so the failure mode is described as a
class and §3/§4 are one instance of it rather than the whole claim. -/

/-- **STEP 1 — an unbound variable evaluates to `0`.**  `GExpr.eval`'s `.var` arm is
`((env.find? …).map (·.2)).getD 0` (`GateLang.lean:57`), so a name the environment does not resolve
is indistinguishable from a name bound to zero.  This is the root cause. -/
theorem eval_var_of_unbound (env : VarEnv) (aenv : ArrEnv) (s : String)
    (h : env.find? (fun p => p.1 == s) = none) :
    (GExpr.var s).eval env aenv = 0 := by
  simp [GExpr.eval, h]

/-- **STEP 2 — a `forRange` with no trips instantiates to `Circ.skip`.**

`Circ.instantiate`'s `forRange` arm folds `List.range (hi.eval − lo.eval)` from `.skip`; with
truncated `Nat` subtraction, `hi.eval ≤ lo.eval` makes the range empty and the fold returns its
seed.  ⚠ The result is `.skip`, **not** `none` and **not** a `.call`: every fuel-based and
call-based guard reports success on it. -/
theorem instantiate_forRange_of_no_trips
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ)
    (h : hi.eval env aenv ≤ lo.eval env aenv) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b) = Circ.skip := by
  have hz : hi.eval env aenv - lo.eval env aenv = 0 := Nat.sub_eq_zero_of_le h
  simp [Circ.instantiate, hz]

/-- **STEP 3 — and its cost is the ZERO record, not `none`.**

`Circ.costN?`'s `forRange` arm folds from `some {}`; an empty range returns that seed.  So the
deleted loop reports a DEFINED cost of zero — an under-fuelled loop would report `none`, but a
zero-trip one reports success.  ⇒ "the cost is `some`" certifies nothing about non-emptiness. -/
theorem costN_forRange_of_no_trips
    (n : Nat) (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (h : hi.eval env aenv ≤ lo.eval env aenv) :
    (Circ.forRange v lo hi b).costN? n env aenv = some {} := by
  have hz : hi.eval env aenv - lo.eval env aenv = 0 := Nat.sub_eq_zero_of_le h
  simp [Circ.costN?, hz]

/-- **THE THREE STEPS COMPOSED — the whole failure mode in one statement.**

If the loop bound is an unbound variable and the lower bound is `0`, then the instantiated loop is
`Circ.skip` and its cost record is zero.  Any theorem whose content is carried by that loop is
VACUOUS at such an environment, and every `hasCall` / `cost? = some _` guard passes. -/
theorem unbound_loop_bound_deletes_the_loop
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v s : String) (b : Circ)
    (h : env.find? (fun p => p.1 == s) = none) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v (GExpr.lit 0) (GExpr.var s) b)
        = Circ.skip
    ∧ (Circ.forRange v (GExpr.lit 0) (GExpr.var s) b).costN? 0 env aenv = some {} := by
  have hle : (GExpr.var s).eval env aenv ≤ (GExpr.lit 0).eval env aenv := by
    rw [eval_var_of_unbound env aenv s h]
    exact Nat.zero_le _
  exact ⟨instantiate_forRange_of_no_trips genv aenv fuel env v _ _ b hle,
         costN_forRange_of_no_trips 0 env aenv v _ _ b hle⟩

/-- **THE OTHER HALF OF THE DICHOTOMY — one trip is already enough to make the loop a `.seq`.**

`Circ.instantiate`'s `forRange` arm folds `.seq` from the seed `.skip`, and `List.range (m+1)` ends
in `[m]`, so the outermost node of a loop with at least one trip is a `.seq`.  With
`instantiate_forRange_of_no_trips` this makes "is the instantiated loop `Circ.skip`?" EXACTLY the
question "is the trip count zero?" — which is why binding `numWinMul` positively is not merely
prudent but sufficient to rule out the deletion.

⚠ This is a SHAPE guarantee only, at abstract parameters.  It says the loop emitted something; it
does not say the something is arithmetic.  The Toffoli floor of §3 is the statement with content,
and it is available only where the term reduces. -/
theorem instantiate_forRange_of_some_trip
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ)
    (h : lo.eval env aenv < hi.eval env aenv) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b) ≠ Circ.skip := by
  obtain ⟨m, hm⟩ : ∃ m, hi.eval env aenv - lo.eval env aenv = m + 1 :=
    ⟨hi.eval env aenv - lo.eval env aenv - 1, by omega⟩
  simp only [Circ.instantiate, hm, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  intro hcon
  exact Circ.noConfusion hcon

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.eval_var_of_unbound
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.instantiate_forRange_of_no_trips
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.instantiate_forRange_of_some_trip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.costN_forRange_of_no_trips
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.unbound_loop_bound_deletes_the_loop

/-! ## §2. THE TWO ENVIRONMENTS AND THE PROBE LEAF. -/

/-- `idealEnvG` with `numWinMul` simply ABSENT — the state EVERY environment that predates the
2026-08-13 split was left in.  It is the shipped environment minus one entry and nothing else. -/
def unboundEnvG : VarEnv := idealEnvG.filter (fun p => p.1 != "numWinMul")

/-- **THE ONE-ENTRY DIFFERENCE**, so §3/§4 are attributable to `numWinMul` and to nothing else.
`numWinMul` is unbound on the left and `8` on the right; the four other names the runway loop's
address arithmetic reads agree. -/
theorem unboundEnvG_differs_only_in_numWinMul :
    unboundEnvG.find? (fun p => p.1 == "numWinMul") = none
    ∧ idealEnvG.find? (fun p => p.1 == "numWinMul") = some ("numWinMul", 8)
    ∧ unboundEnvG.find? (fun p => p.1 == "numWin") = idealEnvG.find? (fun p => p.1 == "numWin")
    ∧ unboundEnvG.find? (fun p => p.1 == "wMul") = idealEnvG.find? (fun p => p.1 == "wMul")
    ∧ unboundEnvG.find? (fun p => p.1 == "bits") = idealEnvG.find? (fun p => p.1 == "bits")
    ∧ unboundEnvG.find? (fun p => p.1 == "pieceLen")
        = idealEnvG.find? (fun p => p.1 == "pieceLen")
    ∧ unboundEnvG.find? (fun p => p.1 == "gSep") = idealEnvG.find? (fun p => p.1 == "gSep") :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **THE PROBE — ONE `gMultiplyAddRwLoaded` LEAF**, i.e. one (exponent window, pass) block of
stage 4.  This is the innermost object the `numWinMul` loop lives in.

⚠ Every argument is a `GExpr.var`, so the ENVIRONMENT is what distinguishes §3 from §4.  Pinning
them as literals — as `GE2021Stage4Footprint.cfMulAddLeaf` does for its own purpose — would make the
negative control unstateable, because `numWinMul` would no longer be read from the environment.

⚠⚠ EIGHTEEN arguments.  `GadgetDef.params.zip args` TRUNCATES: a 17-argument call against the
18-parameter gadget does NOT error, it silently mis-binds.  §5 re-runs `callsWellFormed`. -/
def mulAddLeaf (m pass : Nat) : Circ :=
  Circ.call "gMultiplyAddRwLoaded"
    [GExpr.var "wExp", GExpr.var "wMul", GExpr.var "W", GExpr.var "bits", GExpr.var "gSep",
     GExpr.var "pieceLen", GExpr.var "pBase", GExpr.var "wBase", GExpr.var "addrZone",
     GExpr.var "expWire", GExpr.lit m, GExpr.lit m, GExpr.lit pass,
     GExpr.var "numWin", GExpr.var "numWinMul", GExpr.var "tSize", GExpr.var "ctrl",
     GExpr.var "cb"] MapExpr.idM

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.unboundEnvG_differs_only_in_numWinMul

/-! ## §3. ★★★★★★ THE POSITIVE GUARD — THE ARITHMETIC IS THERE.

The instantiated runway multiply-add has a STRICTLY POSITIVE Toffoli count.  This is the check that
`hasCall` cannot make: `hasCall = false` holds on both sides of §4, and only the floor below
separates them. -/

set_option maxRecDepth 20000 in
/-- **★★★★★★ THE SHIPPED RUNWAY MULTIPLY-ADD EMITS `192` TOFFOLIS** — `8` windows × `24` each.

Stated as the exact record so a drift is a build failure rather than a weaker theorem; `0 < toff`
follows in the next declaration and is the guard proper. -/
theorem shipped_mulAdd_cost :
    (Circ.instantiate idealEnv arrs 59991 idealEnvG (mulAddLeaf 0 0)).cost? idealEnvG arrs
      = some { t := 1344, toff := 192, cliff := 1336, rot := 0, meas := 104 } := rfl

set_option maxRecDepth 20000 in
/-- **★★★★★★ THE GUARD.  `0 < toff` AT THE SHIPPED ENVIRONMENT.**

⚠ Written through `Option.map (·.toff)` and `∃`, not through `.getD {}`: `getD` would silently turn
the `none` an under-fuelled instantiation produces into a zero record, i.e. would turn a DIFFERENT
failure into this one.  The existential forces the cost to be DEFINED and the Toffoli count to be
positive, in one statement. -/
theorem shipped_mulAdd_toff_pos :
    ∃ c : Cost,
      (Circ.instantiate idealEnv arrs 59991 idealEnvG (mulAddLeaf 0 0)).cost? idealEnvG arrs
        = some c
      ∧ 0 < c.toff := by
  refine ⟨_, shipped_mulAdd_cost, ?_⟩
  show 0 < 192
  norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.shipped_mulAdd_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.shipped_mulAdd_toff_pos

/-! ## §4. ⚠★★★★★★ THE ATTRIBUTABLE NEGATIVE CONTROL — §3 IS FALSE AT AN UNBOUND ENVIRONMENT. -/

/-- ⚠★★★★★★ **THE SAME LEAF, THE SAME FUEL, THE SAME `GadgetEnv` AND `ArrEnv` — AND IT IS EMPTY.**

The only difference from §3 is that `numWinMul` is not bound
(`unboundEnvG_differs_only_in_numWinMul`).  The instantiated leaf is literally `Circ.skip`, so its
Toffoli count is `0` and §3's guard is FALSE here.

⇒ §3 is a separating obligation, not a restatement of the shipped numbers. -/
theorem unbound_mulAdd_is_skip :
    Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0) = Circ.skip := rfl

/-- …and therefore its Toffoli count is `0`: §3's `0 < toff` is refuted at this environment. -/
theorem unbound_mulAdd_toff_zero :
    ((Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).cost? unboundEnvG arrs).map
        (·.toff) = some 0
    ∧ ¬ (∃ c : Cost,
          (Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).cost?
              unboundEnvG arrs = some c
          ∧ 0 < c.toff) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨c, hc, hpos⟩
  have : c = ({} : Cost) := by
    have h : (Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).cost?
        unboundEnvG arrs = some ({} : Cost) := rfl
    rw [h] at hc
    exact (Option.some.inj hc).symm
  rw [this] at hpos
  -- ⚠ NOT `decide`: standing gate 1 forbids `decide` in a real theorem.  `({} : Cost).toff` is
  -- definitionally `0`, and `Nat.lt_irrefl` closes it.
  exact absurd (show 0 < 0 from hpos) (Nat.lt_irrefl 0)

/-- ⚠⚠★★★★★★ **AND `hasCall` IS `false` ON BOTH SIDES — THE BLINDNESS, AS A THEOREM.**

This is the whole point of the file.  The repo's standard "fully lowered" certificate cannot
distinguish a correctly instantiated 4609-node multiply-add from a `Circ.skip`.  Recorded here so
that no future lane can quote `hasCall = false` as evidence that a stage is present. -/
theorem hasCall_cannot_see_the_deletion :
    (Circ.instantiate idealEnv arrs 59991 idealEnvG (mulAddLeaf 0 0)).hasCall = false
    ∧ (Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).hasCall = false
    ∧ Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0) = Circ.skip :=
  ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.unbound_mulAdd_is_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.unbound_mulAdd_toff_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity.hasCall_cannot_see_the_deletion

/-! ## §5. THE `#eval` COLUMN — untrusted, and separate on purpose.

⚠ `#eval` is Lean's compiled evaluator, NOT the kernel.  Nothing here is evidence for anything in
§1–§4; it is here so the constants are re-derivable and so a program-layer edit that moves them is
visible in the build log.

**ARITY PROBES (gate 4).**  `GadgetDef.params.zip args` truncates, so an arity mismatch mis-binds
SILENTLY — a 17-argument call against the 18-parameter `gMultiplyAddRwLoaded` bound `numWinMul` to
`tSize = 32` and produced a 16× cost record with no complaint. -/

#eval (mulAddLeaf 0 0).callsWellFormed idealEnv                             -- true
#eval FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor.callsWellFormed idealEnv -- true
#eval FormalRV.Shor.Program.GE2021Paper.ge2021FullShor.callsWellFormed idealEnv            -- true

-- THE WINDOW COUNTS, on both sides.
#eval idealEnvG.find? (fun p => p.1 == "numWinMul")                         -- some (…, 8)
#eval unboundEnvG.find? (fun p => p.1 == "numWinMul")                       -- none
#eval idealEnvG.find? (fun p => p.1 == "numWin")                            -- some (…, 2)

-- THE COST RECORDS §3/§4 kernel-check.
#eval (Circ.instantiate idealEnv arrs 59991 idealEnvG (mulAddLeaf 0 0)).cost? idealEnvG arrs
  -- some { t := 1344, toff := 192, cliff := 1336, rot := 0, meas := 104 }
#eval (Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).cost? unboundEnvG arrs
  -- some { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 }

-- ⚠ THE BLIND GUARD, on both sides.
#eval (Circ.instantiate idealEnv arrs 59991 idealEnvG (mulAddLeaf 0 0)).hasCall     -- false
#eval (Circ.instantiate idealEnv arrs 59991 unboundEnvG (mulAddLeaf 0 0)).hasCall   -- false

end FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity
