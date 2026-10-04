import FormalRV.QParamSpecPPM.CompilationClauses.OutcomeTransfer
import FormalRV.QParamSpecPPM.Semantics.OutcomeForget
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail

/-!
# Discharging outcome budgets by resource retention and basis-input normalization

The compiler's existing frame closure implies preservation of outcome readouts when the
retained list includes their records. Basis-writer inputs have operator norm at most one.
For events whose read window fits the ambient register, `2^(2*dim) * epsilon` is consequently
a conservative absolute probability budget. None of these facts assumes a normalized input.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeBudget

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.OutcomeTransfer
open FormalRV.QParamSpecPPM.OutcomeError FormalRV.QParamSpecPPM.OutcomeForget
open scoped Matrix.Norms.L2Operator

/-- Every record inspected by the parsed outcome expression is retained. -/
noncomputable def retains (de : DefEnv) (fuel : Nat) (c : Ctx) (kept : List Nat) :
    Outcomes → Prop
  | .none => True
  | .prCmp band _ _ _ => ∀ w ∈ band.wires de fuel c, w ∈ kept
  | .prPred pr _ _ => ∀ j < eventWidth de fuel c pr, c.recBase + j ∈ kept
  | .and l r => retains de fuel c kept l ∧ retains de fuel c kept r

theorem readoutsClose_of_retained (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kept : List Nat) (o : Outcomes) (hr : retains de fuel c kept o)
    (ρ σ : DensityMat dim)
    (he : forgetRest dim (restWires dim kept) ρ = forgetRest dim (restWires dim kept) σ) :
    readoutsClose de fuel c dim ρ σ 0 o := by
  induction o with
  | none => trivial
  | prCmp band val =>
    have h := bandReadsProb_eq_of_forget_eq dim kept (band.wires de fuel c)
      (toN (SExpr.evalF de fuel c val)) hr ρ σ he
    simp only [readoutsClose, h, sub_self, abs_zero, le_refl]
  | prPred pr =>
    have h := eventProb_eq_of_forget_eq de fuel c dim pr kept hr ρ σ he
    simp only [readoutsClose, h, sub_self, abs_zero, le_refl]
  | and l r hl hr' => exact ⟨hl hr.1, hr' hr.2⟩

/-- The frame proof already present in the compiler certificate supplies resource transparency. -/
theorem conditions_of_retained {dim : Nat} {w : Witness dim} {checks}
    (hv : Verified w checks) (e : Option SExpr)
    (hb : rows w (fun c pre _ ↦
      retains w.defs w.specFuel c w.data w.targetSpec.outcomes ∧
      budgetWellFormed w.defs w.specFuel c e ∧
      factor w.defs w.specFuel c dim w.targetSpec.outcomes * w.error c *
        ‖inputDensity w.defs w.specFuel c dim pre‖ ≤ budgetValue w.defs w.specFuel c e)) :
    OutcomeTransfer.conditions w e := by
  have h := rows_and (hv.get .localFrame) hb
  unfold OutcomeTransfer.conditions rows at *
  refine underBinders_mp1 w.defs w.specFuel w.targetSpec.binders w.context _ _ ?_ h
  intro c hh
  cases ha : w.targetSpec.assumes with
  | none => simp only [ha] at hh
  | some pre =>
    cases hp : w.targetSpec.ensures with
    | none => simp only [ha, hp] at hh
    | some post =>
      simp only [ha, hp] at hh ⊢
      obtain ⟨⟨hf, hclean, _⟩, hr, hwf, hbound⟩ := hh
      exact ⟨hwf, readoutsClose_of_retained _ _ _ _ _ _ hr _ _ (hf _ hclean), hbound⟩

/-- A basis density is a star projection, so its operator norm is at most one. -/
theorem basis_density_norm_le (dim : Nat) (g : Nat → Bool) :
    ‖f_to_vec dim g * (f_to_vec dim g).conjTranspose‖ ≤ 1 := by
  apply IsStarProjection.norm_le
  constructor
  · change (f_to_vec dim g * (f_to_vec dim g).conjTranspose) *
      (f_to_vec dim g * (f_to_vec dim g).conjTranspose) = _
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (f_to_vec dim g).conjTranspose,
      FormalRV.Shor.ProgramAdapters.CircPairRail.f_to_vec_unit, Matrix.one_mul]
  · change (f_to_vec dim g * (f_to_vec dim g).conjTranspose).conjTranspose = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Normalization follows from the parsed basis writer, not from an implicit global convention. -/
theorem inputDensity_norm_le (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pre : Assertion) (w : Writer) (hk : pre.ket = .w w) (hw : isBasisWriter w = true) :
    ‖inputDensity de fuel c dim pre‖ ≤ 1 := by
  unfold inputDensity Assertion.toVec
  rw [hk, toVec_of_isBasis de fuel c dim w hw]
  exact basis_density_norm_le dim _

/-- The event-enumeration factor needs only a bound on the parsed read-window width. -/
noncomputable def eventWidthsFit (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    Outcomes → Prop
  | .none | .prCmp _ _ _ _ => True
  | .prPred pr _ _ => eventWidth de fuel c pr ≤ dim
  | .and l r => eventWidthsFit de fuel c dim l ∧ eventWidthsFit de fuel c dim r

theorem factor_le (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (o : Outcomes)
    (hw : eventWidthsFit de fuel c dim o) : factor de fuel c dim o ≤ (2 : ℝ) ^ (2 * dim) := by
  have hdim : (1 : ℝ) ≤ (2 : ℝ) ^ dim := one_le_pow₀ (by norm_num)
  have hsquare : (2 : ℝ) ^ dim * 2 ^ dim = 2 ^ (2 * dim) := by
    rw [← pow_add]
    congr 1
    omega
  induction o with
  | none => exact pow_nonneg (by norm_num) _
  | prCmp =>
    change bandFactor dim ≤ _
    have h := mul_le_mul_of_nonneg_right hdim (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) dim)
    simpa only [bandFactor, Nat.cast_pow, Nat.cast_ofNat, one_mul, hsquare] using h
  | prPred pr =>
    have hpow : (2 : ℝ) ^ eventWidth de fuel c pr ≤ 2 ^ dim := by
      exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) hw
    have h := mul_le_mul_of_nonneg_right hpow (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) dim)
    simpa only [factor, eventFactor, bandFactor, Nat.cast_pow, Nat.cast_ofNat, hsquare] using h
  | and l r hl hr => exact max_le (hl hw.1) (hr hw.2)

/-- A closed conservative budget for every basis-input row, suitable for printed specifications. -/
theorem conservative_probability_budget (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pre : Assertion) (w : Writer) (hk : pre.ket = .w w) (hw : isBasisWriter w = true)
    (o : Outcomes) (ho : eventWidthsFit de fuel c dim o) (ε : ℝ) (hε : 0 ≤ ε) :
    factor de fuel c dim o * ε * ‖inputDensity de fuel c dim pre‖ ≤
      (2 : ℝ) ^ (2 * dim) * ε := by
  calc
    _ ≤ factor de fuel c dim o * ε * 1 :=
      mul_le_mul_of_nonneg_left (inputDensity_norm_le de fuel c dim pre w hk hw)
        (mul_nonneg (factor_nonneg _ _ _ _ _) hε)
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (factor_le de fuel c dim o ho) hε

#verify_clean FormalRV.QParamSpecPPM.OutcomeBudget.conditions_of_retained
#verify_clean FormalRV.QParamSpecPPM.OutcomeBudget.inputDensity_norm_le
#verify_clean FormalRV.QParamSpecPPM.OutcomeBudget.conservative_probability_budget

end FormalRV.QParamSpecPPM.OutcomeBudget
