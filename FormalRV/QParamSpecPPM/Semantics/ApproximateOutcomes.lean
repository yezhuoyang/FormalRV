import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec

/-!
# Approximate meanings for the existing outcome clauses

`outcomes P within probability <= e` retains the source comparison and permits an absolute
error of at most `e` in each reported probability. Equality, lower bounds, upper bounds, and
conjunctions use the existing outcome interpreter. A missing annotation means exactness.
The budget is real, nonnegative, and explicitly supplied, using the quantum budget validator.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateOutcomes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec

/-- Reuse the existing error-expression interpreter; its ket field is never inspected. -/
private def budgetAssertion (e : Option SExpr) : Assertion := { ket := default, err := e }

noncomputable def budgetValue (de : DefEnv) (fuel : Nat) (c : Ctx) (e : Option SExpr) : ℝ :=
  errorValue de fuel c (budgetAssertion e)

noncomputable def budgetWellFormed (de : DefEnv) (fuel : Nat) (c : Ctx)
    (e : Option SExpr) : Prop := errorWellFormed de fuel c (budgetAssertion e)

theorem budgetValue_none (de : DefEnv) (fuel : Nat) (c : Ctx) :
    budgetValue de fuel c none = 0 := rfl

theorem budgetValue_some (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) :
    budgetValue de fuel c (some e) = (SExpr.evalF de fuel c e).re := rfl

theorem budgetWellFormed_none (de : DefEnv) (fuel : Nat) (c : Ctx) :
    budgetWellFormed de fuel c none := by
  simp [budgetWellFormed, budgetAssertion, errorWellFormed, errorArraysBound,
    errorInputsSupplied, errorValue]

/-- A probability is within the written tolerance of one satisfying the original comparison. -/
def comparisonWithin (op : CmpOp) (actual bound δ : ℝ) : Prop :=
  ∃ ideal : ℝ, CmpOp.relR op ideal bound ∧ |actual - ideal| ≤ δ

theorem comparisonWithin_zero (op : CmpOp) (actual bound : ℝ) :
    comparisonWithin op actual bound 0 ↔ CmpOp.relR op actual bound := by
  constructor
  · rintro ⟨ideal, hi, hd⟩
    have h : actual = ideal := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))
    exact h.symm ▸ hi
  · intro h
    exact ⟨actual, h, by simp⟩

theorem comparisonWithin_eq (actual bound δ : ℝ) :
    comparisonWithin .eq actual bound δ ↔ |actual - bound| ≤ δ := by
  simp [comparisonWithin, CmpOp.relR]

/-- An annotated source lower bound gives the expected conservative target lower bound. -/
theorem comparisonWithin_ge {actual bound δ : ℝ}
    (h : comparisonWithin .ge actual bound δ) : bound - δ ≤ actual := by
  obtain ⟨ideal, hi, hd⟩ := h
  have hlow := (abs_le.mp hd).1
  change bound ≤ ideal at hi
  linarith

theorem comparisonWithin_le {actual bound δ : ℝ}
    (h : comparisonWithin .le actual bound δ) : actual ≤ bound + δ := by
  obtain ⟨ideal, hi, hd⟩ := h
  have hupp := (abs_le.mp hd).2
  change ideal ≤ bound at hi
  linarith

/-- Approximate interpretation of exactly the source outcome AST, without rewriting its event. -/
noncomputable def outcomesWithin (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (δ : ℝ) : Outcomes → Prop
  | .none => True
  | .prCmp band val op bound =>
      comparisonWithin op
        (bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) ρ).re
        (SExpr.evalF de fuel c bound).re δ
  | .prPred pr op bound =>
      comparisonWithin op (eventProb de fuel c dim ρ pr).re (SExpr.evalF de fuel c bound).re δ
  | .and l r => outcomesWithin de fuel c dim ρ δ l ∧ outcomesWithin de fuel c dim ρ δ r

/-- Only the actual readouts are compared; no target specification is assumed. -/
noncomputable def readoutsClose (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (δ : ℝ) : Outcomes → Prop
  | .none => True
  | .prCmp band val _ _ =>
      |(bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) ρ).re -
        (bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) σ).re| ≤ δ
  | .prPred pr _ _ =>
      |(eventProb de fuel c dim ρ pr).re - (eventProb de fuel c dim σ pr).re| ≤ δ
  | .and l r => readoutsClose de fuel c dim ρ σ δ l ∧ readoutsClose de fuel c dim ρ σ δ r

theorem outcomesWithin_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) (o : Outcomes) :
    outcomesWithin de fuel c dim ρ 0 o ↔ outcomesHolds de fuel c dim ρ o := by
  induction o with
  | none => rfl
  | prCmp => exact comparisonWithin_zero _ _ _
  | prPred => exact comparisonWithin_zero _ _ _
  | and l r hl hr => exact and_congr hl hr

theorem outcomesWithin_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (δ : ℝ) (o : Outcomes)
    (hs : outcomesHolds de fuel c dim σ o) (hd : readoutsClose de fuel c dim ρ σ δ o) :
    outcomesWithin de fuel c dim ρ δ o := by
  induction o with
  | none => trivial
  | prCmp => exact ⟨_, hs, hd⟩
  | prPred => exact ⟨_, hs, hd⟩
  | and l r hl hr => exact ⟨hl hs.1 hd.1, hr hs.2 hd.2⟩

/-- The target channel's outcome column, with the source's own binder and guard discipline. -/
noncomputable def approxSpecOutcomesOf (b : SpecBlock) (e : Option SExpr)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' ↦
    SProp'.holds de fuel c' b.requires.guard →
    budgetWellFormed de fuel c' e ∧
      match b.assumes with
      | some pre => outcomesWithin de fuel c' dim
          (c_eval C (QParamSpec.Hoare.PreparedState de fuel c' dim pre)) (budgetValue de fuel c' e)
          b.outcomes
      | none => b.outcomes = .none)

/-- Omitting the probability annotation recovers the existing exact outcome checker. -/
theorem approxSpecOutcomesOf_none (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    approxSpecOutcomesOf b none de fuel c dim C ↔ specOutcomesOf b de fuel c dim C := by
  unfold approxSpecOutcomesOf specOutcomesOf
  constructor
  · apply underBinders_mp1
    intro c' h hg
    obtain ⟨_, hp⟩ := h hg
    cases ha : b.assumes with
    | none => simpa only [ha] using hp
    | some pre =>
      simp only [ha, budgetValue_none] at hp
      exact (outcomesWithin_zero _ _ _ _ _ _).mp hp
  · apply underBinders_mp1
    intro c' h hg
    refine ⟨budgetWellFormed_none _ _ _, ?_⟩
    have hp := h hg
    cases ha : b.assumes with
    | none => simpa only [ha] using hp
    | some pre =>
      simp only [ha] at hp
      exact (outcomesWithin_zero _ _ _ _ _ _).mpr hp

end FormalRV.QParamSpecPPM.ApproximateOutcomes
