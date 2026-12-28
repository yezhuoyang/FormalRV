import FormalRV.QParamSpecPPM.Resources.ResourceExpressions

/-!
# Soundness of the resource emitter's index translation

This module proves that the resource emitter's index translation preserves natural arithmetic, including
truncated subtraction, remainder by zero, arrays and shadowed loop parameters. `IndexContext` and
`IndexInputs` state the inputs, and `index_value_local` and `index_value` are the soundness results.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.Shor.Program.GateLang FormalRV.QParamSpec.QParamSpec

/-- Agreement is exact, not agreement after rounding a specification value. -/
structure IndexContext (env : VarEnv) (ae : ArrEnv) (c : Ctx) : Prop where
  vars : ∀ name, c.lookupVar name = ((GExpr.var name).eval env ae : ℂ)
  arrays : ∀ name k, c.lookupArr name k = ((GExpr.idx name (.lit k)).eval env ae : ℂ)

/-- Only the natural-valued inputs actually read by this index must agree. Other context
entries may contain dimensions, real approximation budgets, or complex specification data.
An array is constrained at the selected element, not at every element of that array. -/
def IndexInputs (env : VarEnv) (ae : ArrEnv) (c : Ctx) : GExpr → Prop
  | .var name => c.lookupVar name = ((GExpr.var name).eval env ae : ℂ)
  | .lit _ => True
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b =>
      IndexInputs env ae c a ∧ IndexInputs env ae c b
  | .idx name i => IndexInputs env ae c i ∧
      c.lookupArr name (i.eval env ae) = ((GExpr.idx name i).eval env ae : ℂ)
  | .ifLt a b x y => IndexInputs env ae c a ∧ IndexInputs env ae c b ∧
      IndexInputs env ae c x ∧ IndexInputs env ae c y
  | .recBand .. | .tableMax .. => True

theorem IndexContext.inputs {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : IndexContext env ae c) (e : GExpr) : IndexInputs env ae c e := by
  induction e with
  | var name => exact h.vars name
  | lit n => trivial
  | recBand lo hi stride ihlo ihhi ihstride => trivial
  | tableMax name bound ih => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | div a b iha ihb | pow a b iha ihb | mod a b iha ihb => exact ⟨iha, ihb⟩
  | idx name i ih => exact ⟨ih, by simpa [nexpr_eval] using! h.arrays name (i.eval env ae)⟩
  | ifLt a b x y iha ihb ihx ihy => exact ⟨iha, ihb, ihx, ihy⟩

theorem IndexContext.withVar {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : IndexContext env ae c) (v : String) (k : Nat) :
    IndexContext ((v, k) :: env) ae (c.withVar v (k : ℂ)) := by
  constructor
  · intro name
    by_cases hn : v = name
    · subst name; simp [Ctx.lookupVar, Ctx.withVar, nexpr_eval]
    · simpa [Ctx.lookupVar, Ctx.withVar, nexpr_eval, hn] using! h.vars name
  · intro name i
    simpa only [Ctx.lookupArr, Ctx.withVar, nexpr_eval] using! h.arrays name i

private theorem eval_clamped_sub (de : DefEnv) (fuel : Nat) (c : Ctx)
    (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ))
    (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (.max (.lit 0) (.sub a b)) = ((x - y : Nat) : ℂ) := by
  rw [evalF_max_any, evalF_lit_any, evalF_sub_any, ha, hb]
  simp only [Nat.cast_zero, Complex.zero_re, Complex.sub_re, Complex.natCast_re]
  by_cases h : y ≤ x
  · have hc : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    rw [ite_eq_left (sub_nonneg.mpr hc), Nat.cast_sub h]
  · have hc : (x : ℝ) < (y : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge h)
    rw [ite_eq_right (not_le.mpr (sub_neg.mpr hc)), Nat.sub_eq_zero_of_le (by omega)]
    simp only [Nat.cast_zero]

private theorem eval_ite (de : DefEnv) (fuel : Nat) (c : Ctx)
    (op : CmpOp) (a b x y : SExpr) :
    SExpr.evalF de fuel c (.iteCmp op a b x y) =
      if cmpHolds op (SExpr.evalF de fuel c a) (SExpr.evalF de fuel c b) then
        SExpr.evalF de fuel c x else SExpr.evalF de fuel c y := by simp [SExpr.evalF]

/-- Evaluation depends only on the explicitly tracked reads of the original index. -/
theorem index_value_local (e : GExpr) (s : SExpr) (translated : index e = .ok s)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (context : IndexInputs env ae c e) :
    SExpr.evalF de fuel c s = (e.eval env ae : ℂ) := by
  induction e generalizing s with
  | var v => cases translated; exact (evalF_var_any de fuel c v).trans context
  | lit n => cases translated; exact evalF_lit_any de fuel c n
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | div a b iha ihb | pow a b iha ihb | mod a b iha ihb =>
    cases ha : index a with
    | error err => simp [index, ha, bind, Except.bind] at translated
    | ok sa =>
      cases hb : index b with
      | error err => simp [index, ha, hb, bind, Except.bind] at translated
      | ok sb =>
        simp only [index, ha, hb] at translated
        cases translated
        have va := iha sa ha context.1
        have vb := ihb sb hb context.2
        first
        | exact evalF_add_nat de fuel c _ _ _ _ va vb
        | exact eval_clamped_sub de fuel c _ _ _ _ va vb
        | exact evalF_mul_nat de fuel c _ _ _ _ va vb
        | exact evalF_fdiv_nat de fuel c _ _ _ _ va vb
        | (rw [evalF_pow_any, va, vb, toI_natCast, zpow_natCast]; simp [nexpr_eval])
        | (rw [eval_ite, vb, evalF_lit_any, Nat.cast_zero];
           by_cases hz : b.eval env ae = 0
           · simp [cmpHolds, hz, va, nexpr_eval]
           · have hc : (b.eval env ae : ℂ) ≠ 0 := by exact_mod_cast hz
             rw [show cmpHolds .eq (b.eval env ae : ℂ) (0 : ℂ) = false by
               simp [cmpHolds, hc]]
             exact evalF_mod_nat de fuel c _ _ _ _ (Nat.pos_of_ne_zero hz) va vb)
  | idx name i ih =>
    cases hi : index i with
    | error err => simp [index, hi] at translated
    | ok si =>
      simp only [index, hi] at translated
      cases translated
      rw [evalF_idx_any, ih si hi context.1]
      simpa only [toN, toI_natCast, Int.toNat_natCast, nexpr_eval] using!
        context.2
  | ifLt a b x y iha ihb ihx ihy =>
    cases ha : index a <;> cases hb : index b <;> cases hx : index x <;>
      cases hy : index y <;> simp [index, ha, hb, hx, hy, bind, Except.bind] at translated
    cases translated
    rw [eval_ite, iha _ ha context.1, ihb _ hb context.2.1,
      ihx _ hx context.2.2.1, ihy _ hy context.2.2.2]
    simp only [cmpHolds, Complex.natCast_re, nexpr_eval, decide_eq_true_eq]
    split_ifs <;> norm_cast at *
  | recBand lo hi stride ihlo ihhi ihstride => simp [index] at translated
  | tableMax name bound ih => simp [index] at translated

/-- A successful existing translation is correct for every valuation and evaluator fuel.
The emitter refuses the record-dependent constructor and the table maximum, so neither satisfies
`translated`. -/
theorem index_value (e : GExpr) (s : SExpr) (translated : index e = .ok s)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (context : IndexContext env ae c) :
    SExpr.evalF de fuel c s = (e.eval env ae : ℂ) :=
  index_value_local e s translated de fuel env ae c (context.inputs e)

#verify_clean IndexContext.withVar
#verify_clean IndexContext.inputs
#verify_clean index_value_local
#verify_clean index_value

end FormalRV.QParamSpecPPM.ResourceExpressions
