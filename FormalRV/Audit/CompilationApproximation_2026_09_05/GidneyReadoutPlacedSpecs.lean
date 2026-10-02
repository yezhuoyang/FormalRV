import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutLayout
import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutOutcomes

/-! Spatial and outcome obligations for the parsed source rows at arbitrary admitted
strided placements. Existing source/target input and definition congruences are reused. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedSpecs

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutLayout
open GidneyReadoutSpecs (sourceSpec targetSpec sourceDefs pre post source_fields)

def specContext (dim : Nat) (p : Layout) : Ctx := Obligation.ctxOfEnv dim p.values

def boundContext (dim : Nat) (p : Layout) (x : Nat) : Ctx :=
  (specContext dim p).withVar "x" (x : ℂ)

theorem data_end (dim : Nat) (p : Layout) (x F : Nat) :
    toN (SExpr.evalF sourceDefs F (boundContext dim p x)
      (.add (.var "base") (.mul (.var "stride") (.var "W")))) = p.base+p.stride*p.width := by
  have h : SExpr.evalF sourceDefs F (boundContext dim p x)
      (.add (.var "base") (.mul (.var "stride") (.var "W"))) =
      ((p.base+p.stride*p.width : Nat) : ℂ) := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,Layout.values,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF]
  rw [h,toN_natCast]

theorem record_end (dim : Nat) (p : Layout) (x F : Nat) :
    toN (SExpr.evalF sourceDefs F (boundContext dim p x)
      (.add (.var "cb") (.var "W"))) = p.recordBase+p.width := by
  have h : SExpr.evalF sourceDefs F (boundContext dim p x)
      (.add (.var "cb") (.var "W")) = ((p.recordBase+p.width : Nat) : ℂ) := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,Layout.values,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF]
  rw [h,toN_natCast]

theorem pre_wires (dim : Nat) (p : Layout) (x F : Nat) :
    ∀ w ∈ Assertion.wires sourceDefs F (boundContext dim p x) pre, w < p.dataEnd := by
  intro w hw
  simp [pre,GidneyReadoutSpecs.mxSource,Assertion.wires,Ket.wires,Writer.wires] at hw
  rcases hw with hw | hw
  · have h := BandWireBounds.range _ _ _ _ _ _ hw
    rw [record_end] at h
    exact h.trans_le p.record_fit
  · have h := BandWireBounds.strided _ _ _ _ _ _ _ hw
    rw [data_end] at h
    exact h.trans_le p.data_fit

theorem post_wires (dim : Nat) (p : Layout) (x F : Nat) :
    ∀ w ∈ Assertion.wires sourceDefs F (boundContext dim p x) post, w < p.dataEnd := by
  intro w hw
  simp [post,GidneyReadoutSpecs.mxSource,Assertion.wires,Ket.wires,Writer.wires] at hw
  have h := BandWireBounds.strided _ _ _ _ _ _ _ hw
  rw [data_end] at h
  exact h.trans_le p.data_fit

theorem spatial (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv) :
    ExactSourceSpec.SpatialInputs sourceDefs F (specContext dim p) (sourceSpec xBasis) none
      p.dataEnd ((generated xBasis dim p ae).draft.guards p.values) 0 := by
  unfold ExactSourceSpec.SpatialInputs
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1,(source_fields xBasis).2.2]
  change ∀ x : Nat, _ → _
  intro x hx
  refine ⟨?_,rfl,?_,pre_wires dim p x F,post_wires dim p x F,?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue]
  · simp [ApproximateSpec.errorValue]
  · change ∀ r ∈ (generated xBasis dim p ae).draft.guards p.values, _
    rw [guards_pin]
    intro r hr
    cases hr

theorem outcome_wires (xBasis : Bool) (dim : Nat) (p : Layout) (x F : Nat) :
    ScopedOutcomeTransport.wiresBelow sourceDefs F (boundContext dim p x) p.dataEnd
      (sourceSpec xBasis).outcomes := by
  cases xBasis
  · intro w hw
    have h : w ∈ Band.wires sourceDefs F (boundContext dim p x)
        (.range .q (.var "cb") (.add (.var "cb") (.var "W"))) := hw
    have h' := BandWireBounds.range _ _ _ _ _ _ h
    rw [record_end] at h'
    exact h'.trans_le p.record_fit
  · trivial

theorem outcome_inputs (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim) :
    GuardedOutcomeTransport.Inputs sourceDefs F (specContext dim p) dim (sourceSpec xBasis)
      none none p.dataEnd (RegionComposition.pool p.syndrome (p.dataEnd+3*p.width)
        (p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width))
      ((generated xBasis dim p ae).draft.guards p.values) 0 := by
  have hi := ExactSourceSpec.inputs_of_spatial (dim := dim) (M := p.syndrome)
    (lo := p.dataEnd+3*p.width)
    (hi := p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width)
    (by omega) (by omega) (by cases xBasis <;> simp [Layout.syndrome] <;> omega) hfit
    (spatial xBasis dim p F ae)
  unfold ExactSourceSpec.Inputs at hi
  unfold GuardedOutcomeTransport.Inputs
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1]
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1,(source_fields xBasis).2.2] at hi
  change ∀ x : Nat, _ → _ at hi ⊢
  intro x hx hg
  refine ⟨ApproximateOutcomes.budgetWellFormed_none _ _ _,(hi x hx).2.2.1,?_,
    outcome_wires xBasis dim p x F,?_⟩
  · rw [guards_pin]
    intro r hr
    cases hr
  · simp only [mul_zero,zero_mul,ApproximateOutcomes.budgetValue_none,le_refl]

#verify_clean data_end
#verify_clean record_end
#verify_clean pre_wires
#verify_clean post_wires
#verify_clean spatial
#verify_clean outcome_wires
#verify_clean outcome_inputs

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedSpecs
