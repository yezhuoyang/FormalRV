import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTelescoping

/-!
# Source evaluation of `dlogAfter`

This module evaluates the source's `dlogAfter` recurrence. The accumulator invariant is the selected
previous-prime table sum modulo `2^D`, including the final clearing iteration: `dlogAfter_app_value` shows
that the recurrence telescopes across all processed primes, and `dlogAfter_tail_zero` that the final source
iteration clears the accumulator for every exponent word.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogAfter
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs evalF_iteCmp_any)
open HoareDlogValues HoareLoop1Value HoareDlogTelescoping HoareDlogTables

private def prev : SExpr := .sub (.var "i") (.lit 1)
private theorem dlog_shape : gDefs.find? (fun q ↦ q.1 == "dlogAfter") =
    some ("dlogAfter", ⟨["i", "y"], [],
      .iteCmp .eq (.var "i") (.lit 0) (.lit 0)
        (.app "pyLoop1" [.var "P", .var "mx", .var "D", .var "w1", .var "W1",
          prev, .app "dlogAfter" [prev, .var "y"], .var "y"])⟩) := rfl

/-- The actual source recurrence telescopes across all processed primes. -/
theorem dlogAfter_app_value (i F : Nat) (c : Ctx) (I Y : SExpr)
    (p mx d w j y : Nat) (T : Tables) (hT : T.At c)
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ))
    (hi : SExpr.evalF gDefs (F + 2 * i + j + w + 9) c I = (i : ℂ))
    (hy : SExpr.evalF gDefs (F + 2 * i + j + w + 9) c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + 2 * i + j + w + 10) c (.app "dlogAfter" [I, Y]) =
      ((weightedWindows j w y (dPrevN T p j w i) % 2 ^ d : Nat) : ℂ) := by
  induction i generalizing F c I Y with
  | zero =>
    rw [evalF_app_any gDefs (F + 2 * 0 + j + w + 9) c
      "dlogAfter" "dlogAfter" _ _ dlog_shape]
    simp only [List.map_cons, List.map_nil, hi, hy]
    rw [evalF_iteCmp_any, evalF_var_any, evalF_lit_any]
    norm_num [Ctx.lookupVar, cmpHolds, evalF_lit_any, previous_zero]
  | succ i ih =>
    rw [evalF_app_any gDefs (F + 2 * (i + 1) + j + w + 9) c
      "dlogAfter" "dlogAfter" _ _ dlog_shape]
    simp only [List.map_cons, List.map_nil, hi, hy]
    let cc : Ctx := { c with vars := [("i", ((i + 1 : Nat) : ℂ)), ("y", (y : ℂ))] ++ c.vars }
    rw [show F + 2 * (i + 1) + j + w + 9 = F + 2 * i + j + w + 11 by omega]
    change SExpr.evalF gDefs (F + 2 * i + j + w + 11) cc _ = _
    have chp : cc.lookupVar "P" = (p : ℂ) := by
      simpa [cc, Ctx.lookupVar] using hp
    have chm : cc.lookupVar "mx" = (mx : ℂ) := by
      simpa [cc, Ctx.lookupVar] using hm
    have chd : cc.lookupVar "D" = (d : ℂ) := by
      simpa [cc, Ctx.lookupVar] using hd
    have chw : cc.lookupVar "w1" = (w : ℂ) := by
      simpa [cc, Ctx.lookupVar] using hw
    have chj : cc.lookupVar "W1" = (j : ℂ) := by
      simpa [cc, Ctx.lookupVar] using hj
    have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = ((i + 1 : Nat) : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vy (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vprev (f : Nat) : SExpr.evalF gDefs f cc prev = (i : ℂ) := by
      simpa only [Nat.add_sub_cancel] using
        valN_sub gDefs f cc _ _ (i + 1) 1 (vi f) (evalF_lit_any _ _ _ _) (by omega)
    have hrec := ih F cc prev (.var "y") hT chp chm chd chw chj (vprev _) (vy _)
    rw [evalF_iteCmp_any, vi, evalF_lit_any]
    have hcond : cmpHolds .eq ((i + 1 : Nat) : ℂ) (0 : ℂ) = false := by
      simp only [cmpHolds, decide_eq_false_iff_not]
      exact_mod_cast Nat.succ_ne_zero i
    simp only [Nat.cast_zero, hcond, Bool.false_eq_true, ↓reduceIte]
    have hloop := pyLoop1_app_value (F + 2 * i + 2) cc
      (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "W1")
      prev (.app "dlogAfter" [prev, .var "y"]) (.var "y")
      p mx d w j i (weightedWindows j w y (dPrevN T p j w i) % 2 ^ d) y T hT j chj
      (valN_var _ _ _ _ _ chp) (valN_var _ _ _ _ _ chm)
      (valN_var _ _ _ _ _ chd) (valN_var _ _ _ _ _ chw)
      (valN_var _ _ _ _ _ chj) (vprev _) (by
        rw [show F + 2 * i + 2 + j + w + 8 = F + 2 * i + j + w + 10 by omega]
        exact hrec) (vy _) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [show F + 2 * i + 2 + j + w + 9 = F + 2 * i + j + w + 11 by omega] at hloop
    simpa only [iteration_telescopes, previous_succ] using hloop

/-- The final source iteration clears the accumulator for every exponent word. -/
theorem dlogAfter_tail_zero (F : Nat) (c : Ctx) (P Y : SExpr) (p mx d w j y : Nat)
    (T : Tables) (hT : T.At c)
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ))
    (hP : SExpr.evalF gDefs (F + 2 * (p + 1) + j + w + 9) c P = ((p + 1 : Nat) : ℂ))
    (hY : SExpr.evalF gDefs (F + 2 * (p + 1) + j + w + 9) c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + 2 * (p + 1) + j + w + 10) c (.app "dlogAfter" [P, Y]) = 0 := by
  simpa only [previous_succ, current_tail, Nat.zero_mod, Nat.cast_zero] using
    dlogAfter_app_value (p + 1) F c P Y p mx d w j y T hT hp hm hd hw hj hP hY

#verify_clean dlogAfter_app_value
#verify_clean dlogAfter_tail_zero
end FormalRV.Audit.Gidney2025.HoareDlogAfter

