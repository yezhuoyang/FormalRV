import FormalRV.QParamSpecPPM.Capsules.TFrameClosure
import FormalRV.QParamPPM.Quarter.GenericQuarterPhysical

/-!
# Locality and future-resource support of T injection junk

The conditional quarter is composed with the actual prefix junk. All premises describe
individual resource wires; no semantic assertion about the enclosing T gadget is assumed.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TResourceComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.TFrameClosure
open FormalRV.QParamPPM.GenericTProduction (positiveJ)
open FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterChannel
open Matrix

theorem resourceLocal_comp {dim : Nat} (U : Square dim)
    (J₁ J₂ : DensityMat dim → DensityMat dim)
    (h₁ : ResourceLocal U J₁) (h₂ : ResourceLocal U J₂) :
    ResourceLocal U (J₂ ∘ J₁) := by
  intro ρ
  change U * J₂ (J₁ ρ) * Uᴴ = J₂ (J₁ (U * ρ * Uᴴ))
  rw [h₂, h₁]

/-- The positive injection junk commutes with every operator supported away from its
eight resource wires, including the record guarding its conditional quarter correction. -/
theorem positive_resourceLocal {dim A ar a0 a1 B br b0 b1 : Nat} (U : Square dim)
    (hUA : CommutesAt U A) (hUr : CommutesAt U ar)
    (hU0 : CommutesAt U a0) (hU1 : CommutesAt U a1)
    (hUB : CommutesAt U B) (hUbr : CommutesAt U br)
    (hUb0 : CommutesAt U b0) (hUb1 : CommutesAt U b1) :
    ResourceLocal U (positiveJ dim A ar a0 a1 B br b0 b1) := by
  exact resourceLocal_comp U _ _ (qrJunk_resourceLocal U hUA hUr hU0 hU1)
    (FormalRV.QParamSpecPPM.ConditionalCapsule.resourceLocal U _
      (qrJunk_resourceLocal U hUB hUbr hUb0 hUb1)
      (hU0.proj true) (hU0.proj false))

/-- An entire future clean pool remains available after the positive injection junk. -/
theorem positive_preserves_clean {dim A ar a0 a1 B br b0 b1 : Nat} {W : List Nat}
    (ha0 : a0 < dim) (hb0 : b0 < dim) (hW : ∀ w ∈ W, w < dim)
    (hA : ∀ w ∈ W, w ∉ [A, ar, a0, a1])
    (hB : ∀ w ∈ W, w ∉ [B, br, b0, b1])
    {ρ : DensityMat dim} (hρ : CleanOn dim W ρ) :
    CleanOn dim W (positiveJ dim A ar a0 a1 B br b0 b1 ρ) := by
  intro w hw
  have hs : CleanOn dim [w] ρ := by
    intro v hv
    have hvw := List.mem_singleton.mp hv
    subst v
    exact hρ w hw
  exact positive_preserves_reset ha0 hb0 (hW w hw) (hA w hw) (hB w hw) ρ hs w (by simp)

/-- The final negative quarter introduces only its own four additional resource wires. -/
theorem negative_resourceLocal {dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat}
    (U : Square dim) (hUA : CommutesAt U A) (hUr : CommutesAt U ar)
    (hU0 : CommutesAt U a0) (hU1 : CommutesAt U a1)
    (hUB : CommutesAt U B) (hUbr : CommutesAt U br)
    (hUb0 : CommutesAt U b0) (hUb1 : CommutesAt U b1)
    (hUC : CommutesAt U C) (hUcr : CommutesAt U cr)
    (hUc0 : CommutesAt U c0) (hUc1 : CommutesAt U c1) :
    ResourceLocal U (negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1) := by
  exact resourceLocal_comp U _ _
    (positive_resourceLocal U hUA hUr hU0 hU1 hUB hUbr hUb0 hUb1)
    (qrJunk_resourceLocal U hUC hUcr hUc0 hUc1)

theorem negative_preserves_clean {dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat}
    {W : List Nat} (ha0 : a0 < dim) (hb0 : b0 < dim) (hc0 : c0 < dim)
    (hW : ∀ w ∈ W, w < dim)
    (hA : ∀ w ∈ W, w ∉ [A, ar, a0, a1])
    (hB : ∀ w ∈ W, w ∉ [B, br, b0, b1])
    (hC : ∀ w ∈ W, w ∉ [C, cr, c0, c1])
    {ρ : DensityMat dim} (hρ : CleanOn dim W ρ) :
    CleanOn dim W (negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 ρ) := by
  apply qrJunk_keeps_clean hc0 _ _ (positive_preserves_clean ha0 hb0 hW hA hB hρ)
  intro w hw
  have hs : w ≠ C ∧ w ≠ cr ∧ w ≠ c0 ∧ w ≠ c1 := by
    simpa only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, and_true]
      using! hC w hw
  exact ⟨hW w hw, hs⟩

#verify_clean FormalRV.QParamPPM.TResourceComposition.positive_resourceLocal
#verify_clean FormalRV.QParamPPM.TResourceComposition.positive_preserves_clean
#verify_clean FormalRV.QParamPPM.TResourceComposition.negative_resourceLocal
#verify_clean FormalRV.QParamPPM.TResourceComposition.negative_preserves_clean

end FormalRV.QParamPPM.TResourceComposition
