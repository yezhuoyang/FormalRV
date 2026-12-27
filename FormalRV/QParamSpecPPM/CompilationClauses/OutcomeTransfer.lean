import FormalRV.QParamSpecPPM.Semantics.ApproximateOutcomes
import FormalRV.QParamSpecPPM.Semantics.OutcomeError
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation

/-!
# Source outcome specifications transferred through the compiler certificate

The numerical bound comes from the actual Born readout, the local compiler certificate, and
resource transparency. The source outcome theorem is reused. There is no assumed target
probability theorem, normalized-input convention, or assumed whole-program approximation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeTransfer

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.OutcomeError
open scoped Matrix.Norms.L2Operator

/-- A conservative continuity factor for every probability in an outcome conjunction. -/
noncomputable def factor (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) : Outcomes → ℝ
  | .none => 0
  | .prCmp _ _ _ _ => bandFactor dim
  | .prPred pr _ _ => eventFactor de fuel c dim pr
  | .and l r => max (factor de fuel c dim l) (factor de fuel c dim r)

theorem factor_nonneg (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (o : Outcomes) :
    0 ≤ factor de fuel c dim o := by
  induction o with
  | none => exact le_rfl
  | prCmp => exact bandFactor_nonneg dim
  | prPred pr => exact eventFactor_nonneg de fuel c dim pr
  | and l r hl _ => exact hl.trans (le_max_left _ _)

theorem readoutsClose_mono (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (o : Outcomes) {δ η : ℝ} (hδη : δ ≤ η)
    (h : readoutsClose de fuel c dim ρ σ δ o) : readoutsClose de fuel c dim ρ σ η o := by
  induction o with
  | none => trivial
  | prCmp => exact h.trans hδη
  | prPred => exact h.trans hδη
  | and l r hl hr => exact ⟨hl h.1, hr h.2⟩

theorem readoutsClose_trans (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ τ : DensityMat dim) (o : Outcomes) (δ η : ℝ)
    (h₁ : readoutsClose de fuel c dim ρ σ δ o)
    (h₂ : readoutsClose de fuel c dim σ τ η o) :
    readoutsClose de fuel c dim ρ τ (δ + η) o := by
  induction o with
  | none => trivial
  | prCmp => exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  | prPred => exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  | and l r hl hr => exact ⟨hl h₁.1 h₂.1, hr h₁.2 h₂.2⟩

/-- The factor bounds the existing readouts on arbitrary matrices. -/
theorem readoutsClose_of_norm (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (o : Outcomes) :
    readoutsClose de fuel c dim ρ σ (factor de fuel c dim o * ‖ρ - σ‖) o := by
  induction o with
  | none => trivial
  | prCmp band val => exact bandReadsProb_re_le dim _ _ ρ σ
  | prPred pr => exact eventProb_re_le de fuel c dim pr ρ σ
  | and l r hl hr =>
    exact ⟨readoutsClose_mono de fuel c dim ρ σ l
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hl,
      readoutsClose_mono de fuel c dim ρ σ r
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hr⟩

theorem readoutsClose_of_error (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ ρin : DensityMat dim) (o : Outcomes) (ε : ℝ)
    (h : ‖ρ - σ‖ ≤ ε * ‖ρin‖) :
    readoutsClose de fuel c dim ρ σ (factor de fuel c dim o * ε * ‖ρin‖) o := by
  apply readoutsClose_mono de fuel c dim ρ σ o _ (readoutsClose_of_norm de fuel c dim ρ σ o)
  simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left h (factor_nonneg de fuel c dim o)

/-- Reuse the existing source outcome column under its unchanged binders, guards and events. -/
theorem source_outcomes {source target : SpecBlock} (h : SameClauses source target)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hs : specOutcomesOf source de fuel c dim C) : specOutcomesOf target de fuel c dim C := by
  unfold specOutcomesOf specOutcomes at hs ⊢
  simpa only [h.binders, h.requires, h.assumes, h.outcomes] using! hs

/-- Extra outcome obligations: a valid written budget and transparency of resource junk.
The matrix error itself is derived from `Verified`, rather than assumed in this record. -/
noncomputable def conditions {dim : Nat} (w : Witness dim) (e : Option SExpr) : Prop :=
  rows w (fun c pre _ ↦
    let ρin := QParamSpec.Hoare.PreparedState w.defs w.specFuel c dim pre
    let ρs := c_eval w.sourceModel ρin
    budgetWellFormed w.defs w.specFuel c e ∧
      readoutsClose w.defs w.specFuel c dim (w.junk c ρs) ρs 0 w.targetSpec.outcomes ∧
      factor w.defs w.specFuel c dim w.targetSpec.outcomes * w.error c * ‖ρin‖ ≤
        budgetValue w.defs w.specFuel c e)

/-- Source proof plus local compilation certificates proves the annotated target outcome row. -/
theorem outcomes_of_verified {dim : Nat} {w : Witness dim} {checks}
    (hv : Verified w checks) (e : Option SExpr)
    (hs : specOutcomesOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hc : conditions w e) (actual : BaseCom dim)
    (he : ∀ ρ, c_eval actual ρ = c_eval w.targetModel ρ) :
    approxSpecOutcomesOf w.targetSpec e w.defs w.specFuel w.context dim actual := by
  have hsource := source_outcomes (hv.get .preservedClauses) _ _ _ _ _ hs
  have hrows := rows_and (hv.get .localCompilation) (rows_and (hv.get .cleanResources) hc)
  unfold specOutcomesOf at hsource
  unfold rows at hrows
  unfold approxSpecOutcomesOf
  refine underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _ _ ?_
    hsource hrows
  intro c hsource hrow hguard
  cases ha : w.targetSpec.assumes with
  | none => simp only [ha] at hrow
  | some pre =>
    cases hp : w.targetSpec.ensures with
    | none => simp only [ha, hp] at hrow
    | some post =>
      simp only [ha, hp] at hrow
      obtain ⟨hcert, hclean, hwf, hj, hb⟩ := hrow
      refine ⟨hwf, ?_⟩
      simp only [ha] at hsource ⊢
      have hn := hcert.sound _ hclean
      have hd := readoutsClose_of_error w.defs w.specFuel c dim _ _ _
        w.targetSpec.outcomes (w.error c) hn
      have ht := readoutsClose_trans w.defs w.specFuel c dim _ _ _ w.targetSpec.outcomes _ 0 hd hj
      simp only [add_zero] at ht
      rw [he]
      exact outcomesWithin_of_source _ _ _ _ _ _ _ _ (hsource hguard)
        (readoutsClose_mono _ _ _ _ _ _ _ hb ht)

/-- The actual target denotation and both state and outcome columns follow together. -/
theorem semantic_spec_of_verified {dim : Nat} {w : Witness dim} {checks}
    (hv : Verified w checks) (e : Option SExpr)
    (hs : specOutcomesOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hc : conditions w e) :
    ∃ actual : BaseCom dim,
      FormalRV.QParamPPM.Synthesis.denote w.policy w.rawGadgets w.targetFuel w.arrays dim
        w.ancBase w.recordBase w.measurementAnc w.env w.target = some actual ∧
      approxSpecTriple w.targetSpec w.defs w.specFuel w.context dim actual ∧
      approxSpecOutcomesOf w.targetSpec e w.defs w.specFuel w.context dim actual := by
  obtain ⟨_, hg, _, ht⟩ := hv.get .executionPins
  obtain ⟨actual, hd, he⟩ := ht.denote hg
  refine ⟨actual, hd, ?_, outcomes_of_verified hv e hs hc actual he⟩
  obtain ⟨_, _, other, ho, hq⟩ := hv.sound
  have h : other = actual := Option.some.inj (ho.symm.trans hd)
  exact h ▸ hq

#verify_clean FormalRV.QParamSpecPPM.OutcomeTransfer.readoutsClose_of_error
#verify_clean FormalRV.QParamSpecPPM.OutcomeTransfer.outcomes_of_verified
#verify_clean FormalRV.QParamSpecPPM.OutcomeTransfer.semantic_spec_of_verified

end FormalRV.QParamSpecPPM.OutcomeTransfer
