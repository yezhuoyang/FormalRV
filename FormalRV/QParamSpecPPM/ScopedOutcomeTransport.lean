import FormalRV.QParamSpecPPM.ApproximateRegionComposition
import FormalRV.QParamSpecPPM.OutcomeForget
import FormalRV.QParamSpecPPM.OutcomeTransfer
import FormalRV.QParamSpecPPM.SpecErrorProbability

/-! Outcome transport derived from the same local compilation capsule as the quantum column.
Resource transparency is proved from the capsule's applied-frame contract and the actual read
wires. Clients check wire bounds, clean inputs and a scalar probability budget, never a target
probability theorem. An inherited source outcome tolerance is added exactly once. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedOutcomeTransport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

noncomputable def wiresBelow (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat) :
    Outcomes → Prop
  | .none => True
  | .prCmp band _ _ _ => ∀ w ∈ band.wires de fuel c, w < D
  | .prPred pr _ _ => ∀ j < eventWidth de fuel c pr, c.recBase + j < D
  | .and l r => wiresBelow de fuel c D l ∧ wiresBelow de fuel c D r

theorem transparent {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (o : Outcomes)
    (hw : wiresBelow de fuel c D o) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M lo hi) ρ) :
    readoutsClose de fuel c dim (J (c_eval Cs ρ)) (c_eval Cs ρ) 0 o := by
  have hf := region.frame (List.range D) (fun w hw ↦ List.mem_range.mp hw) _
    (region.source_preserves lo hi region.record_after region.record_before ρ hρ)
  induction o with
  | none => trivial
  | prCmp band val op bound =>
    have he := OutcomeForget.bandReadsProb_eq_of_forget_eq dim (List.range D)
      (band.wires de fuel c) (toN (SExpr.evalF de fuel c val))
      (fun w hm ↦ List.mem_range.mpr (hw w hm)) _ _ hf
    change |(bandReadsProb ..).re - (bandReadsProb ..).re| ≤ 0
    rw [he, sub_self, abs_zero]
  | prPred pr op bound =>
    have he := OutcomeForget.eventProb_eq_of_forget_eq de fuel c dim pr (List.range D)
      (fun j hj ↦ List.mem_range.mpr (hw j hj)) _ _ hf
    change |(eventProb ..).re - (eventProb ..).re| ≤ 0
    rw [he, sub_self, abs_zero]
  | and l r hl hr => exact ⟨hl hw.1, hr hw.2⟩

theorem readout_error {dim D M lo hi : Nat} {Cp Cs actual : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (o : Outcomes)
    (hw : wiresBelow de fuel c D o) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M lo hi) ρ) :
    readoutsClose de fuel c dim (c_eval actual ρ) (c_eval Cs ρ)
      (OutcomeTransfer.factor de fuel c dim o * ε * ‖ρ‖) o := by
  have h := OutcomeTransfer.readoutsClose_trans de fuel c dim _ _ _ o _ 0
    (OutcomeTransfer.readoutsClose_of_error de fuel c dim _ _ ρ o ε (lower ρ hρ))
    (transparent region de fuel c o hw ρ hρ)
  simpa only [add_zero] using h

/-- Every condition is about the parsed source row, address placement or written scalar
budget. The guard is exactly the outcome interpreter's existing guard, under its binders. -/
noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler inherited : Option SExpr)
    (D : Nat) (W : List Nat) (ε : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    SProp'.holds de fuel c' source.requires.guard →
    budgetWellFormed de fuel c' (SpecErrorEmission.combine compiler (.lit 1) inherited) ∧
      match source.assumes with
      | none => True
      | some pre =>
        CleanOn dim W (inputDensity de fuel c' dim pre) ∧
        wiresBelow de fuel c' D source.outcomes ∧
        OutcomeTransfer.factor de fuel c' dim source.outcomes * ε *
          ‖inputDensity de fuel c' dim pre‖ ≤ budgetValue de fuel c' compiler

theorem approximate_source {dim D M lo hi : Nat} {Cp Cs actual : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler inherited quantum : Option SExpr) (continuity : SExpr)
    (hs : approxSpecOutcomesOf source inherited de fuel c dim Cs)
    (hi : Inputs de fuel c dim source compiler inherited D (pool M lo hi) ε) :
    approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
      (SpecErrorEmission.combine compiler (.lit 1) inherited) de fuel c dim actual := by
  unfold approxSpecOutcomesOf at hs ⊢
  unfold Inputs at hi
  simp only [SpecErrorEmission.block]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hi
  intro c' hs hi hg
  obtain ⟨_, hs⟩ := hs hg
  obtain ⟨hwf, hi⟩ := hi hg
  refine ⟨hwf, ?_⟩
  cases ha : source.assumes with
  | none => simpa only [ha] using hs
  | some pre =>
    simp only [ha] at hs hi ⊢
    obtain ⟨hclean, hw, hb⟩ := hi
    exact SpecErrorEmission.emitted_outcomes de fuel c' dim _ _ compiler inherited
      source.outcomes hs (OutcomeTransfer.readoutsClose_mono de fuel c' dim _ _
        source.outcomes hb (readout_error region lower de fuel c' source.outcomes hw _ hclean))

theorem exact_source {dim D M lo hi : Nat} {Cp Cs actual : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler quantum : Option SExpr) (continuity : SExpr)
    (hs : specOutcomesOf source de fuel c dim Cs)
    (hi : Inputs de fuel c dim source compiler none D (pool M lo hi) ε) :
    approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
      compiler de fuel c dim actual := by
  have h := approximate_source region lower de fuel c source compiler none quantum continuity
    ((approxSpecOutcomesOf_none ..).mpr hs) hi
  cases compiler <;> exact h

#verify_clean transparent
#verify_clean readout_error
#verify_clean approximate_source
#verify_clean exact_source

end FormalRV.QParamSpecPPM.ScopedOutcomeTransport
