import FormalRV.QParamSpecPPM.Semantics.Approximation

/-!
# Conditional physical capsules with their actual branch-dependent resource junk

The untaken branch does not execute the gadget and must not receive its junk channel.
This bridge wraps a proved local capsule without requiring its resource channel to be additive.
It applies to the real quarter-rotation correction inside a T injection.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ConditionalCapsule

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open Matrix

noncomputable def conditionalJ {dim : Nat} (r : Nat) (J : DensityMat dim → DensityMat dim)
    (σ : DensityMat dim) : DensityMat dim :=
  J (BaseUCom.proj r dim true * σ * BaseUCom.proj r dim true) +
    BaseUCom.proj r dim false * σ * BaseUCom.proj r dim false

/-- Projecting the completed ideal conditional recovers exactly its two supported branches. -/
theorem reassemble {dim r : Nat} (J : DensityMat dim → DensityMat dim)
    {σ τ : DensityMat dim} (hσ : SuppAt dim r true σ) (hτ : SuppAt dim r false τ) :
    conditionalJ r J (σ + τ) = J σ + τ := by
  have h01 := suppAt_kill (dim := dim) (k := r) (b := false) hτ
  have h10 := suppAt_kill (dim := dim) (k := r) (b := true) hσ
  unfold conditionalJ
  simp only [Matrix.mul_add, Matrix.add_mul, suppAt_keep hσ, suppAt_keep hτ,
    Bool.not_false, Bool.not_true] at h01 h10 ⊢
  rw [h01, h10, add_zero, zero_add]

/-- A data-only source channel keeps the classical record's branch support. -/
theorem support_of_local {dim r : Nat} {Cs : BaseCom dim}
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs))
    {σ : DensityMat dim} (hσ : SuppAt dim r true σ) :
    SuppAt dim r true (c_eval Cs σ) := by
  show BaseUCom.proj r dim true * c_eval Cs σ * BaseUCom.proj r dim true = _
  have h := hlocal σ
  simpa only [BaseUCom.proj_conjTranspose, suppAt_keep hσ] using! h

/-- The local approximation premise is only the child gadget. The parent conditional's
resource map is derived, including the identity action on the untaken branch. -/
theorem exact_on {dim r : Nat} {W Wb : List Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim}
    (h : LowersUpToJunkOn Wb Cp Cs J)
    (hclean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
      (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true))
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs)) :
    LowersUpToJunkOn W (Com.meas r Cp Com.cskip) (Com.meas r Cs Com.cskip)
      (conditionalJ r J) := by
  intro ρ hρ
  have ht := support_of_local hlocal (suppAt_of_proj dim r true ρ)
  have hf := suppAt_of_proj dim r false ρ
  simp only [c_eval, BaseUCom.proj_conjTranspose]
  rw [h _ (hclean ρ hρ), reassemble J ht hf]

theorem zero_error {dim r : Nat} {W Wb : List Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim}
    (h : LowersUpToJunkOn Wb Cp Cs J)
    (hclean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
      (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true))
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs)) :
    ApproxLowersUpToJunkOn W (Com.meas r Cp Com.cskip) (Com.meas r Cs Com.cskip)
      (conditionalJ r J) 0 :=
  approxLowersUpToJunkOn_of_exact (exact_on h hclean hlocal)

/-- Matrix-channel version for a local Pauli rotation without inventing a source command. -/
theorem matrix_on {dim r : Nat} {W Wb : List Nat} {Cp : BaseCom dim}
    {U : Square dim} {J : DensityMat dim → DensityMat dim}
    (h : ∀ σ, CleanOn dim Wb σ → c_eval Cp σ = J (conjBy U σ))
    (hclean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
      (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true))
    (hcomm : U * BaseUCom.proj r dim true = BaseUCom.proj r dim true * U)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    c_eval (Com.meas r Cp Com.cskip) ρ = conditionalJ r J
      (conjBy U (conjBy (BaseUCom.proj r dim true) ρ) +
        conjBy (BaseUCom.proj r dim false) ρ) := by
  have hlocal := conjBy_resourceLocal_of_comm U (BaseUCom.proj r dim true) hcomm.symm
  have hinput := suppAt_of_proj dim r true ρ
  have ht : SuppAt dim r true
      (conjBy U (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true)) := by
    have hh := hlocal (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true)
    simpa only [BaseUCom.proj_conjTranspose, suppAt_keep hinput] using! hh
  have hf := suppAt_of_proj dim r false ρ
  have he := reassemble J ht hf
  simp only [conjBy, BaseUCom.proj_conjTranspose] at he
  simp only [c_eval, conjBy, BaseUCom.proj_conjTranspose]
  rw [h _ (hclean ρ hρ)]
  exact he.symm

/-- A later data rotation commutes with the conditional resource channel whenever it
commutes with the child junk and the guarding record. No additivity premise on J is used. -/
theorem resourceLocal {dim r : Nat} (U : Square dim)
    (J : DensityMat dim → DensityMat dim) (hJ : ResourceLocal U J)
    (ht : U * BaseUCom.proj r dim true = BaseUCom.proj r dim true * U)
    (hf : U * BaseUCom.proj r dim false = BaseUCom.proj r dim false * U) :
    ResourceLocal U (conditionalJ r J) := by
  intro σ
  have hT := conjBy_resourceLocal_of_comm (BaseUCom.proj r dim true) U ht σ
  have hF := conjBy_resourceLocal_of_comm (BaseUCom.proj r dim false) U hf σ
  simp only [conjBy, BaseUCom.proj_conjTranspose] at hT hF
  simp only [conditionalJ, Matrix.mul_add, Matrix.add_mul]
  rw [hJ, hT, hF]

#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.reassemble
#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.support_of_local
#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.exact_on
#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.zero_error
#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.matrix_on
#verify_clean FormalRV.QParamSpecPPM.ConditionalCapsule.resourceLocal

end FormalRV.QParamSpecPPM.ConditionalCapsule
