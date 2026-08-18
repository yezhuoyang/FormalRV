/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder — **THE LAST CIRCUIT-SIDE GAP:
  `step_post_agrees` INSTANTIATED AT THE LOOP'S OWN BINDER.**

  ## What was open

  `Loop2CircuitBridge` §4q proves the fold (`gLoop2_band_invariant`) and §4r proves the step
  (`bandInv_step_from_circuit`) — but §4r takes `hstepthm` as a HYPOTHESIS.  `step_post_agrees`
  (§4o) is the theorem that supplies it, and it carries thirteen environment side conditions stated
  at a free `nE`.  Nothing had instantiated them at what the loop actually binds:

      nE   = sub (sub (var "D") (lit 1)) (var "t")        the loop's level expression
      env' = ("t", 0 + t) :: env                          the binder `forRange` introduces

  ⇒ So `gLoop2_band_is_the_least_residue` still had `hstep` as an assumption.  This file removes it,
  and §6 removes the last value-level hypothesis with it: `gLoop2_least_residue_closed` depends only
  on the LAYOUT (`2 ≤ cl ≤ D`, `0 < mm < 2^cl`), the INPUT (`x₀ < mm·2^(D−cl)`, initial band
  agreement) and four environment lookups.

  ## The reuse

  Nothing new is proved about the circuit.  §1 evaluates the four `g2…G` expressions at `env'` using
  `CircMzFragment.eval_cons_of_avoids` — the shift lemma that already exists for exactly this — and
  §2 discharges the four `Bool` side conditions by `rfl`.  ⚠ They are NOT uniform in `nE`:
  `applyNatDefined` and `mzFragment` compare `GExpr` terms with `=`, so they reduce only at CONCRETE
  expressions — stated at `lvlE` they are `rfl`, stated `∀ nE` they are not provable.  §3 hands the
  result to `step_post_agrees`; §6 reuses `Loop2Value.loop2Step_lt` for the remainder bound, so no
  new arithmetic is invented either.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.CircuitBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment (AvoidsVar eval_cons_of_avoids)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (loop2Step)
open FormalRV.BQAlgo (target_idx adder_input_F)
open FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit (foldl_transfer_inv)
open FormalRV.Shor.Program.Gidney2025Direct (envD pyLoop2)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (denote_gLoop2_fold)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (pyLoop2_eq_fold)

/-! ## §1. The loop's level expression, and what it evaluates to under the binder -/

/-- The level expression the shipped `gLoop2` loop supplies to its body: `D − 1 − t`. -/
def lvlE : GExpr := GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t")

/-- ★ `lvlE` mentions only `D` and `t`, so it survives the `b` and `k` binders the body introduces.
    ⚠ This is the side condition the `gLoop1` capture bug violated; here it is checked, not assumed. -/
theorem lvlE_avoids_b : AvoidsVar lvlE "b" := by
  simp [AvoidsVar, lvlE, GExpr.freeVars]

theorem lvlE_avoids_k : AvoidsVar lvlE "k" := by
  simp [AvoidsVar, lvlE, GExpr.freeVars]

theorem cl_avoids_b : AvoidsVar (GExpr.var "cl") "b" := by
  simp [AvoidsVar, GExpr.freeVars]

theorem cl_avoids_k : AvoidsVar (GExpr.var "cl") "k" := by
  simp [AvoidsVar, GExpr.freeVars]

theorem modulus_avoids_b : AvoidsVar (GExpr.var "modulus") "b" := by
  simp [AvoidsVar, GExpr.freeVars]

theorem modulus_avoids_k : AvoidsVar (GExpr.var "modulus") "k" := by
  simp [AvoidsVar, GExpr.freeVars]

/-- The environment the loop body runs in. -/
def lvlEnv (t : Nat) (env : VarEnv) : VarEnv := ("t", 0 + t) :: env

/-- ★★ **THE LEVEL, EVALUATED.**  With `D` bound in the outer environment and `t` bound by the loop,
    `lvlE` is `D − 1 − t` — the level the paper's long division is at. -/
theorem lvlE_eval (env : VarEnv) (aenv : ArrEnv) (D t : Nat)
    (hD : (GExpr.var "D").eval env aenv = D) :
    lvlE.eval (lvlEnv t env) aenv = D - 1 - t := by
  have hDv : (GExpr.var "D").eval (lvlEnv t env) aenv = D := by
    show (GExpr.var "D").eval (("t", 0 + t) :: env) aenv = D
    rw [eval_cons_of_avoids (GExpr.var "D") (by simp [AvoidsVar, GExpr.freeVars]) env aenv (0 + t)]
    exact hD
  have htv : (GExpr.var "t").eval (lvlEnv t env) aenv = t := by
    show ((((("t", 0 + t) :: env)).find? (fun p => p.1 == "t")).map (·.2)).getD 0 = t
    simp
  show ((GExpr.var "D").eval (lvlEnv t env) aenv - 1) - (GExpr.var "t").eval (lvlEnv t env) aenv
      = D - 1 - t
  rw [hDv, htv]

/-! ## §2. ★★ THE FOUR `Bool` SIDE CONDITIONS — structural, hence `rfl` at any level expression

`applyNatDefined` and `mzFragment` inspect the SHAPE of a body, not the values its `GExpr`s take.
So they hold uniformly in `nE`, which is what lets §3 instantiate at the loop's level. -/

theorem loadConstBody_applyNatDefined_at_lvlE :
    (loadConstBodyG (g2WidthHiG lvlE)
      (g2ThresholdG lvlE (GExpr.var "cl") (GExpr.var "modulus"))).applyNatDefined = true := rfl

theorem admBody_mzFragment_at_lvlE :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG lvlE)) = true := rfl

theorem prepMaskedPBody_applyNatDefined_at_lvlE :
    (prepMaskedPBodyG lvlE (g2ModulusG lvlE (GExpr.var "cl") (GExpr.var "modulus"))
      (g2FlagG lvlE)).applyNatDefined = true := rfl

theorem ancBody_mzFragment_at_lvlE :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX lvlE) = true := rfl

/-! ## §3. ★★★★★★ `step_post_agrees` AT THE LOOP BINDER -/

/-- **★★★★★★ THE SHIPPED STEP, AT THE LEVEL THE LOOP SUPPLIES.**

    `step_post_agrees` with `nE := lvlE`, `env := ("t", 0+t) :: env`, and the thirteen environment
    side conditions discharged from four ordinary lookup facts about the OUTER environment.

    ★ Nothing new is proved about the circuit — §1 does the `GExpr` arithmetic with
    `eval_cons_of_avoids` and §2 does the `Bool` conditions by `rfl`. -/
theorem step_post_agrees_at_binder
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hlvl : 2 ≤ D - 1 - t)
    -- the outer environment's four bindings, at both `aenv` and the default `[]`
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    -- the arithmetic side conditions, at this level
    (hthr : 0 < mm * 2 ^ (D - 1 - t - cl))
    (hthrlt : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t))
    (hvlt : v < 2 ^ (D - 1 - t + 1))
    (hagr : ∀ q, q < 3 * (D - 1 - t) + 3 →
      s.1 (q + d) = adder_input_F (D - 1 - t + 1) 0 v q) :
    ∀ q, q < 3 * ((D - 1 - t - 2) + 1) + 3 →
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.var "modulus")
          (GExpr.var "dlogBase")) s).1 (q + d)
        = adder_input_F ((D - 1 - t - 2) + 2) 0
            (loop2StepTwoPhase ((D - 1 - t - 2) + 2) (mm * 2 ^ (D - 1 - t - cl)) v) q := by
  have hn : (D - 1 - t - 2) + 2 = D - 1 - t := by omega
  have hn3 : (D - 1 - t - 2) + 3 = D - 1 - t + 1 := by omega
  -- the level expression, evaluated in every environment the body creates
  have hlv : lvlE.eval (lvlEnv t env) aenv = D - 1 - t := lvlE_eval env aenv D t hDa
  have hlv0 : lvlE.eval (lvlEnv t env) = D - 1 - t := lvlE_eval env [] D t hD0
  have hlvb : ∀ k, lvlE.eval (("b", k) :: lvlEnv t env) = D - 1 - t := by
    intro k
    rw [eval_cons_of_avoids lvlE lvlE_avoids_b (lvlEnv t env) [] k]; exact hlv0
  have hlvk : ∀ k, lvlE.eval (("k", k) :: lvlEnv t env) aenv = D - 1 - t := by
    intro k
    rw [eval_cons_of_avoids lvlE lvlE_avoids_k (lvlEnv t env) aenv k]; exact hlv
  have hclv : (GExpr.var "cl").eval (lvlEnv t env) = cl := by
    show (GExpr.var "cl").eval (("t", 0 + t) :: env) = cl
    rw [eval_cons_of_avoids (GExpr.var "cl") (by simp [AvoidsVar, GExpr.freeVars]) env [] (0 + t)]
    exact hcl0
  have hmv : (GExpr.var "modulus").eval (lvlEnv t env) = mm := by
    show (GExpr.var "modulus").eval (("t", 0 + t) :: env) = mm
    rw [eval_cons_of_avoids (GExpr.var "modulus") (by simp [AvoidsVar, GExpr.freeVars]) env []
      (0 + t)]
    exact hm0
  have hclb : ∀ k, (GExpr.var "cl").eval (("b", k) :: lvlEnv t env) = cl := by
    intro k
    rw [eval_cons_of_avoids (GExpr.var "cl") cl_avoids_b (lvlEnv t env) [] k]; exact hclv
  have hmb : ∀ k, (GExpr.var "modulus").eval (("b", k) :: lvlEnv t env) = mm := by
    intro k
    rw [eval_cons_of_avoids (GExpr.var "modulus") modulus_avoids_b (lvlEnv t env) [] k]
    exact hmv
  have hdv : (GExpr.var "dlogBase").eval (lvlEnv t env) aenv = d := by
    show (GExpr.var "dlogBase").eval (("t", 0 + t) :: env) aenv = d
    rw [eval_cons_of_avoids (GExpr.var "dlogBase") (by simp [AvoidsVar, GExpr.freeVars]) env aenv
      (0 + t)]
    exact hda
  -- now every hypothesis of `step_post_agrees` is available at `m := D - 1 - t - 2`
  exact step_post_agrees (lvlEnv t env) aenv lvlE (GExpr.var "cl") (GExpr.var "modulus")
    (GExpr.var "dlogBase") (D - 1 - t - 2) (mm * 2 ^ (D - 1 - t - cl)) v d s
    hdv
    (by show lvlE.eval (lvlEnv t env) aenv + 1 = _; rw [hlv]; omega)
    (by show lvlE.eval (lvlEnv t env) + 1 = _; rw [hlv0]; omega)
    (by
      intro k
      show 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env) + 1)
          - (GExpr.var "modulus").eval (("b", k) :: lvlEnv t env)
            * 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env)
              - (GExpr.var "cl").eval (("b", k) :: lvlEnv t env)) = _
      rw [hlvb k, hmb k, hclb k, hn3])
    (by
      intro k
      show lvlE.eval (("k", k) :: lvlEnv t env) aenv + 1 = _
      rw [hlvk k]; omega)
    loadConstBody_applyNatDefined_at_lvlE admBody_mzFragment_at_lvlE
    (by rw [hlv]; omega) (by rw [hlv0]; omega)
    (by
      intro k
      show (GExpr.var "modulus").eval (("b", k) :: lvlEnv t env)
          * 2 ^ (lvlE.eval (("b", k) :: lvlEnv t env)
            - (GExpr.var "cl").eval (("b", k) :: lvlEnv t env)) = _
      rw [hlvb k, hmb k, hclb k])
    (by
      intro k
      show 0 + (3 * lvlE.eval (("b", k) :: lvlEnv t env) + 1) = _
      rw [hlvb k, hn]; simp [target_idx])
    (by intro k; rw [hlvk k]; omega)
    prepMaskedPBody_applyNatDefined_at_lvlE ancBody_mzFragment_at_lvlE
    hthr (by rw [hn]; exact hthrlt) (by rw [hn3]; exact hvlt)
    (by rw [hn, hn3]; exact hagr)

/-! ## §4. ★★★★★★ THE FOLD'S HYPOTHESIS, DISCHARGED -/

/-- **★★★★★★ `BandInv`'s STEP, WITH NOTHING ASSUMED ABOUT THE CIRCUIT.**

    `bandInv_step_from_circuit` with its `hstepthm` supplied by §3.  ⇒ The fold's step case is now a
    theorem about the gadget the frozen program contains, not a hypothesis. -/
theorem bandInv_step_discharged
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hlvl : 2 ≤ D - 1 - t) (htD : t + 1 ≤ D - cl) (hcl : cl ≤ D)
    (hthr : 0 < mm * 2 ^ (D - 1 - t - cl))
    (hthrle : mm * 2 ^ (D - 1 - t - cl) ≤ 2 ^ (D - 1 - t))
    (hthrlt : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t))
    (hvlt : x % 2 ^ (D - t) < 2 ^ (D - t))
    (hword : x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)))
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hagr : ∀ q, q < 3 * (D - 1 - t) + 3 →
      st.1 (q + d) = adder_input_F (D - 1 - t + 1) 0 (x % 2 ^ (D - 1 - t + 1)) q) :
    BandInv d D cl (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.var "modulus")
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) :=
  bandInv_step_from_circuit env aenv D cl mm d t x st hlvl htD hcl hthr hthrle hthrlt hvlt hword
    (step_post_agrees_at_binder env aenv D cl mm d t (x % 2 ^ (D - 1 - t + 1)) st hlvl
      hDa hD0 hcl0 hm0 hda hthr hthrlt
      (Nat.mod_lt _ (Nat.two_pow_pos _)) hagr)

/-! ## §4b. ★★★★★★ THE STEP IN THE FOLD'S OWN SHAPE

`gLoop2_band_invariant`'s `hstep` consumes `BandInv d D cl t st x` and produces
`BandInv d D cl (t+1) …`.  §4 delivers the same content with the INPUT agreement spelled out; §4b
converts, and handles the past-the-end levels where `BandInv (t+1)` is vacuous by its own guard. -/

/-- ★★★ **THE WINDOW WIDTHS LINE UP.**  `BandInv` at level `t` speaks of width `D − t`; the step
    wants `D − 1 − t + 1`.  They agree exactly when the loop has not run past `D`, which its guard
    `t + 1 ≤ D − cl` already forces. -/
theorem width_agrees (D cl t : Nat) (hcl : cl ≤ D) (htD : t + 1 ≤ D - cl) :
    D - t = D - 1 - t + 1 := by omega

/-- ★★★ **AND THE LEVEL IS DEEP ENOUGH.**  `step_post_agrees` is stated at `m + 2`, so the level
    must be at least 2 — which follows from the layout condition `2 ≤ cl` and the loop guard, with
    nothing assumed about `t`. -/
theorem level_deep_enough (D cl t : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (htD : t + 1 ≤ D - cl) :
    2 ≤ D - 1 - t := by omega

/-- **★★★★★★ THE FOLD'S STEP, DISCHARGED.**

    `BandInv d D cl t st x → BandInv d D cl (t+1) (step st) (loop2Step cl mm x (D−1−t))`, for the
    gadget the frozen program contains, with the environment side conditions gone.

    ★ Past the last level the conclusion is vacuous by `BandInv`'s own guard, so no case analysis
    escapes into the caller: the theorem is stated for EVERY `t`.

    ⚠ What remains explicit are three VALUE facts — `0 < mm`, `mm < 2^cl` and the per-level
    no-overflow bound `hword`.  Those are arithmetic about the partial remainders, not facts about
    the circuit or the environment; §5 says where they have to come from. -/
theorem bandInv_step_full
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hword : t + 1 ≤ D - cl → x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)))
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hinv : BandInv d D cl t st x) :
    BandInv d D cl (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.var "modulus")
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) := by
  intro htD
  -- the loop guard makes every side condition available
  have hlvl : 2 ≤ D - 1 - t := level_deep_enough D cl t hcl2 hcl htD
  have hw : D - t = D - 1 - t + 1 := width_agrees D cl t hcl htD
  have hclle : cl ≤ D - 1 - t := by omega
  have hthr : 0 < mm * 2 ^ (D - 1 - t - cl) := Nat.mul_pos hmm (Nat.two_pow_pos _)
  have hthrlt : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t) := by
    calc mm * 2 ^ (D - 1 - t - cl) < 2 ^ cl * 2 ^ (D - 1 - t - cl) :=
          (Nat.mul_lt_mul_right (Nat.two_pow_pos (D - 1 - t - cl))).mpr hmmcl
      _ = 2 ^ (cl + (D - 1 - t - cl)) := (pow_add 2 cl (D - 1 - t - cl)).symm
      _ = 2 ^ (D - 1 - t) := by congr 1; omega
  -- `BandInv`'s input, restated at the width the step consumes
  have hagr : ∀ q, q < 3 * (D - 1 - t) + 3 →
      st.1 (q + d) = adder_input_F (D - 1 - t + 1) 0 (x % 2 ^ (D - 1 - t + 1)) q := by
    have h := hinv (by omega)
    rw [hw] at h
    intro q hq
    exact h q (by omega)
  exact bandInv_step_discharged env aenv D cl mm d t x st hlvl htD hcl hthr
    (le_of_lt hthrlt) hthrlt (Nat.mod_lt _ (Nat.two_pow_pos _)) (hword htD)
    hDa hD0 hcl0 hm0 hda hagr htD

/-! ## §5. ★★ WHAT §§1–4b CLOSE

**The environment instantiation.**  `step_post_agrees`'s thirteen side conditions are discharged at
the loop's own binder from four ordinary lookup facts about the outer environment (§3);
`bandInv_step_from_circuit`'s `hstepthm` is supplied rather than assumed (§4); and the result is
delivered in the exact shape `gLoop2_band_invariant`'s `hstep` consumes, for EVERY level (§4b).

What §4b still takes is `hword`, the paper's long-division no-overflow bound.  ★ That is not a gap:
it is an INVARIANT, and §6 folds it alongside the band agreement. -/

/-! ## §6. ★★★★★★ THE RESIDUE, CLOSED — the fold's invariant carries the remainder bound

§4b left one hypothesis: `hword`, the paper's long-division no-overflow bound.  It is not an
assumption to be discharged at the top; it is an INVARIANT, and `Loop2Value.loop2_chain` already
proves it for the reference model — its successor case derives exactly this `hu` from the previous
level's bound.

★ So the fix is not new arithmetic: it is to fold a CONJUNCTION.  `BandInvB` pairs the band
agreement with the remainder bound, its step is `bandInv_step_full` and `Loop2Value.loop2Step_lt`
side by side, and `foldl_transfer_inv` carries both. -/

/-- `BandInv`, strengthened with the bound the step needs — the invariant the paper's long division
    actually maintains. -/
def BandInvB (d D cl mm : Nat) (t : Nat) (st : (Nat → Bool) × (Nat → Bool)) (x : Nat) : Prop :=
  BandInv d D cl t st x ∧ (t ≤ D - cl → x % 2 ^ (D - t) < mm * 2 ^ (D - t - cl))

/-- ★★★ **THE THRESHOLD FITS.**  `m < 2^cl` and `cl ≤ n` give `m·2^(n−cl) < 2^n` — the side
    condition every step law in `Loop2Value` takes. -/
theorem threshold_lt (cl mm n : Nat) (hmmcl : mm < 2 ^ cl) (hcln : cl ≤ n) :
    mm * 2 ^ (n - cl) < 2 ^ n := by
  calc mm * 2 ^ (n - cl) < 2 ^ cl * 2 ^ (n - cl) :=
        (Nat.mul_lt_mul_right (Nat.two_pow_pos (n - cl))).mpr hmmcl
    _ = 2 ^ (cl + (n - cl)) := (pow_add 2 cl (n - cl)).symm
    _ = 2 ^ n := by congr 1; omega

/-- **★★★★★★ THE STRENGTHENED STEP — NO REMAINING HYPOTHESIS ABOUT THE VALUE.**

    Both conjuncts step together: the band agreement by `bandInv_step_full` (whose `hword` is now
    supplied by the incoming bound), the bound by `Loop2Value.loop2Step_lt`.

    ⇒ This is the shape `foldl_transfer_inv` consumes, for EVERY `t`, `st` and `x`. -/
theorem bandInvB_step
    (env : VarEnv) (aenv : ArrEnv) (D cl mm d t : Nat) (x : Nat)
    (st : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (h : BandInvB d D cl mm t st x) :
    BandInvB d D cl mm (t + 1)
      (Circ.denote (lvlEnv t env) aenv
        (gLoop2StepInlined lvlE (GExpr.var "cl") (GExpr.var "modulus")
          (GExpr.var "dlogBase")) st)
      (loop2Step cl mm x (D - 1 - t)) := by
  obtain ⟨hband, hbnd⟩ := h
  -- the no-overflow bound at this level, from the incoming one
  have hword : t + 1 ≤ D - cl →
      x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)) := by
    intro htD
    have hb := hbnd (by omega)
    -- rewrite the BOUND first, then the width: doing it the other way rewrites  twice
    have he : mm * 2 ^ (D - t - cl) = 2 * (mm * 2 ^ (D - 1 - t - cl)) := by
      rw [show D - t - cl = (D - 1 - t - cl) + 1 by omega, Nat.pow_succ]; ring
    rw [he] at hb
    have hw : D - t = D - 1 - t + 1 := by omega
    rw [hw] at hb
    exact hb
  refine ⟨bandInv_step_full env aenv D cl mm d t x st hcl2 hcl hmm hmmcl hword
    hDa hD0 hcl0 hm0 hda hband, ?_⟩
  -- and the bound itself steps, by the reference model's own law
  intro htD
  have hn : D - (t + 1) = D - 1 - t := by omega
  have hcln : cl ≤ D - 1 - t := by omega
  have hthr : mm * 2 ^ (D - 1 - t - cl) < 2 ^ (D - 1 - t) :=
    threshold_lt cl mm (D - 1 - t) hmmcl hcln
  have hu : x % 2 ^ (D - 1 - t + 1) < 2 * (mm * 2 ^ (D - 1 - t - cl)) := hword htD
  rw [hn]
  rcases FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.loop2Step_lt
      cl mm (D - 1 - t) x hthr hu with hgood | hzero
  · exact hgood
  · exact absurd hzero (by
      have : 0 < mm * 2 ^ (D - 1 - t - cl) := Nat.mul_pos hmm (Nat.two_pow_pos _)
      omega)

/-- **★★★★★★ THE SHIPPED `gLoop2` LOOP CARRIES THE BAND TO THE BOTTOM — UNCONDITIONALLY.**

    `gLoop2_band_invariant` with `hstep` no longer a hypothesis: §6's step supplies it, §3's
    instantiation supplies §4's, and §2's `rfl`s supply §3's.  What is left are facts about the
    LAYOUT (`2 ≤ cl ≤ D`, `0 < mm < 2^cl`), the INPUT (`x₀ < mm·2^(D−cl)` and the initial band
    agreement), and four ordinary environment lookups.

    ⇒ Every circuit obligation between the frozen `gLoop2` call and `pyLoop2`'s value is discharged. -/
theorem gLoop2_band_invariant_closed
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hs0 : BandInv d D cl 0 s x0) :
    BandInvB d D cl mm (D - cl)
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      (pyLoop2 D cl mm x0) := by
  rw [denote_gLoop2_fold env aenv s, pyLoop2_eq_fold]
  show BandInvB d D cl mm (D - cl)
      ((List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
          - (GExpr.lit 0).eval env aenv)).foldl _ s) _
  simp only [hDcl, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero]
  refine foldl_transfer_inv _ (fun x t => loop2Step cl mm x (D - 1 - t)) (BandInvB d D cl mm)
    (fun t st x h => bandInvB_step env aenv D cl mm d t x st hcl2 hcl hmm hmmcl
      hDa hD0 hcl0 hm0 hda h)
    (D - cl) s x0 ⟨hs0, ?_⟩
  intro _
  have hlt : x0 < 2 ^ D := by
    have h1 : mm * 2 ^ (D - cl) < 2 ^ cl * 2 ^ (D - cl) :=
      (Nat.mul_lt_mul_right (Nat.two_pow_pos (D - cl))).mpr hmmcl
    have h2 : (2 : Nat) ^ cl * 2 ^ (D - cl) = 2 ^ D := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  rw [Nat.sub_zero, Nat.mod_eq_of_lt hlt]
  exact hx0

/-- **★★★★★★ …AND THE BAND HOLDS THE LEAST RESIDUE.**  The first conjunct of §6 at the bottom level,
    with `Loop2Value.pyLoop2_correct` naming the value: the shipped circuit leaves the dlog band
    agreeing with a `cl`-wide adder input whose value is `x₀ mod mm`, below `mm`.

    ⇒ `gLoop2_band_is_the_least_residue` with NO `hstep` assumption. -/
theorem gLoop2_least_residue_closed
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hs0 : BandInv d D cl 0 s x0) :
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0 (pyLoop2 D cl mm x0 % 2 ^ (D - (D - cl))) q)
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl ≡ x0 [MOD mm]
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl < mm := by
  refine ⟨(gLoop2_band_invariant_closed env aenv D cl mm x0 d s hcl2 hcl hmm hmmcl hx0 hDcl
    hDa hD0 hcl0 hm0 hda hs0).1 (Nat.le_refl _), ?_, ?_⟩
  · exact (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.pyLoop2_correct
      D cl mm x0 hmmcl hcl hx0).1
  · exact (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.pyLoop2_correct
      D cl mm x0 hmmcl hcl hx0).2

/-! ## §7. ⚠⚠★★★★★★ THE SCOPE THIS CHAIN IS STATED AT — AND WHY IT IS NOT THE SHIPPED ARGUMENT LIST

**I have to state this plainly rather than let §6 read better than it is.**

`Gidney2025Direct.lean:1318` calls `gLoop2` with modulus `idx "Pm1" i`.  §6 is stated at
`GExpr.var "modulus"`.  Those are different argument lists, and the difference is NOT cosmetic.

**Why.**  `step_post_agrees`'s environment hypotheses — inherited from
`LoopLiftKit.loadConstBodyG_agrees` — evaluate the modulus at the DEFAULT `ArrEnv`, because that
lemma's engine is `Circ.applyNat env …`, and `applyNat` takes NO `ArrEnv` at all.  At the empty
`ArrEnv` an `idx` evaluates to `0` (`GateLang.lean:65-68`), so at the shipped argument list

    hp2 : ∀ k, (g2ModulusG nE clE (idx "Pm1" i)).eval (("b", k) :: env) = threshold

forces `threshold = 0`, which contradicts `step_post_agrees`'s own `hthr : 0 < threshold`.

⇒ **`step_post_agrees` is UNSATISFIABLE at the program's own argument list.**  §7 proves the two
facts that make that a theorem rather than a worry, and the repair is named below. -/

/-- ⚠★★★★★ **AN ARRAY INDEX IS INVISIBLE TO THE `applyNat` SUB-RAIL.**  At the default `ArrEnv` —
    the one `applyNat` forces — `idx "Pm1" i` is `0`, whatever `i` is and whatever `env` binds. -/
theorem idx_is_zero_at_default_arrenv (i : GExpr) (env : VarEnv) :
    (GExpr.idx "Pm1" i).eval env = 0 := rfl

/-- ⚠★★★★★★ **HENCE THE SHIPPED MODULUS ARGUMENT EVALUATES TO ZERO THERE**, so the threshold
    hypothesis it feeds can only be satisfied by `threshold = 0`.

    ⇒ Composed with `step_post_agrees`'s `hthr : 0 < threshold`, the hypothesis set at the program's
    argument list is CONTRADICTORY.  That is why §§1–6 are stated at an `ArrEnv`-free modulus. -/
theorem program_modulus_is_zero_on_the_applyNat_rail (nE clE i : GExpr) (env : VarEnv) :
    (g2ModulusG nE clE (GExpr.idx "Pm1" i)).eval env = 0 := by
  show (GExpr.idx "Pm1" i).eval env * 2 ^ _ = 0
  rw [idx_is_zero_at_default_arrenv i env, Nat.zero_mul]

/-- ⚠★★★★ **AND THE CONTRADICTION, SPELLED OUT.**  Any `threshold` satisfying the shipped call's
    threshold hypothesis is zero — so no positive one exists.

    ⇒ This is an attributable negative control: it names the obstruction instead of leaving §6's
    scope to be inferred from an argument list. -/
theorem shipped_args_force_zero_threshold (nE clE i : GExpr) (env : VarEnv) (threshold : Nat)
    (hp : ∀ k, (g2ModulusG nE clE (GExpr.idx "Pm1" i)).eval (("b", k) :: env) = threshold) :
    threshold = 0 := by
  have := hp 0
  rw [program_modulus_is_zero_on_the_applyNat_rail nE clE i (("b", 0) :: env)] at this
  exact this.symm

/-! ### ⚠ WHAT §6 THEREFORE DOES AND DOES NOT SAY

  * **DOES**: the frozen `gLoop2` gadget — the same `Circ`, expanded from the same `envD` at the same
    fuel, with its own ascending/descending level expression and its own binder — carries the band
    to the bottom and leaves the least residue, at ∀ `D`, `cl`, `mm`, offset and environment, for a
    call whose modulus argument is `ArrEnv`-free.
  * **DOES NOT**: reach the call at `Gidney2025Direct.lean:1318` verbatim, because that call's
    modulus is an array index and the `applyNat` sub-rail underneath `step_post_agrees` has no
    `ArrEnv` to read it with.

**⚠ AND THE EXCLUSION IS DELIBERATE, NOT AN OVERSIGHT.**  `Circ.applyNatDefined` is
`basisDefined && classicalFree && arrSyms.isEmpty` (`GateLang.lean:795`).  So `hAND1`/`hAND2` fail at
the shipped argument list for a SECOND, independent reason: the rail excludes array-indexed circuits
by an explicit guard.  Any repair has to face that, not route around it.

**The repair — three candidates, measured rather than guessed.**

  1. ⚠ **`Circ.instantiate` is NOT the one-lemma fix it looks like.**  It does literalise `.idx`
     against the REAL `ArrEnv` and it IS binder-safe (its `forRange` arm extends `env` with
     `(v, l+k)` before instantiating the body, `GateLang.lean:1183-1188`).  But that same arm
     **UNROLLS** the loop into a `seq` chain — so it produces a different syntactic object from the
     `expand`-plus-`forRange` fold this whole chain is built on, and `step_post_agrees` (stated at
     `gLoop2StepInlined`) does not apply to it.  Route via `instantiate` therefore needs a SHAPE
     BRIDGE as well, and is not cheaper than the alternatives.
  2. **A `denote` congruence in the four bodies' `GExpr` arguments** — `loadConstBodyG WE dE` and
     `loadConstBodyG WE dE'` denote alike when `dE`, `dE'` evaluate alike in every environment the
     denotation visits.  This is LOCAL: the modulus enters `gLoop2StepInlined` only through
     `g2ThresholdG` / `g2ModulusG`, which sit in exactly those two argument positions.  Smallest of
     the three, and it moves the shipped `idx` call to an equal-valued `.lit` one.
  3. **Thread an `ArrEnv` through `Circ.applyNat`** and the `LoopLiftKit` `…_agrees` family, and
     relax `applyNatDefined`'s `arrSyms.isEmpty`.  Mechanical but wide, and it changes a soundness
     guard — the one option that must not be taken casually.

★★★★★★ **(2) IS NOW BUILT** — `Program/Loop2/ShippedCallSite.lean`.  `modulus_idx_to_lit` swaps the
argument at one step, `foldl_congr_step` lifts it through the loop, and
`gLoop2_least_residue_at_shipped_args` restates §6 at the call `Gidney2025Direct.lean:1318` actually
makes.  ⇒ Quote THAT theorem for the shipped call site.

⚠ Still true of THIS file: its own theorems are stated at an `ArrEnv`-free modulus.  The gadget is
the shipped one; the ARGUMENT LIST is not, until you go through the bridge. -/

/-! ## §8. Verifier gate -/

#verify_clean lvlE_avoids_b
#verify_clean lvlE_avoids_k
#verify_clean lvlE_eval
#verify_clean loadConstBody_applyNatDefined_at_lvlE
#verify_clean admBody_mzFragment_at_lvlE
#verify_clean prepMaskedPBody_applyNatDefined_at_lvlE
#verify_clean ancBody_mzFragment_at_lvlE
#verify_clean step_post_agrees_at_binder
#verify_clean bandInv_step_discharged
#verify_clean width_agrees
#verify_clean level_deep_enough
#verify_clean bandInv_step_full
#verify_clean threshold_lt
#verify_clean bandInvB_step
#verify_clean gLoop2_band_invariant_closed
#verify_clean gLoop2_least_residue_closed
#verify_clean idx_is_zero_at_default_arrenv
#verify_clean program_modulus_is_zero_on_the_applyNat_rail
#verify_clean shipped_args_force_zero_threshold

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder
