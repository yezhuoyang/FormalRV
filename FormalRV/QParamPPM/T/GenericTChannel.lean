import FormalRV.QParamPPM.T.TProjectionBridge
import FormalRV.QParamPPM.Quarter.GenericQuarterBranch
import FormalRV.QParamPPM.RecordedBranchJunk

/-!
# The recorded T injection channel on an arbitrary Pauli axis

The two recorded measurements and their corrections collapse to one eighth rotation. Its
resource channel is exactly the existing Y-preparation/X-measurement reference and a first-record
mix. The quarter correction here is its proved ideal channel; the conditional capsule theorem
supplies the physical quarter gadget's additional resource channel when connecting allocation.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericTChannel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TPreparation
open FormalRV.QParamPPM.TProjectionBridge FormalRV.QParamSpecPPM.Junk
open Matrix

theorem projHalf_eq_halfProj {dim : Nat} (M : Square dim) (b : Bool) :
    projHalf M b = halfProj dim (signOf b) M := by
  cases b <;> simp [projHalf, halfProj, signOf]

theorem corrected_additive {dim r : Nat} (D : Square dim) (ρ σ : DensityMat dim) :
    corrected D r (ρ + σ) = corrected D r ρ + corrected D r σ := by
  simp only [corrected, conjBy_add]
  abel

theorem corrected_resourceLocal {dim r : Nat} (U D : Square dim)
    (hUD : U * D = D * U)
    (hUp : ∀ b, U * BaseUCom.proj r dim b = BaseUCom.proj r dim b * U) :
    ResourceLocal U (corrected D r) := by
  intro ρ
  change conjBy U (corrected D r ρ) = corrected D r (conjBy U ρ)
  simp only [corrected, conjBy_add, conjBy_comm_of hUD,
    conjBy_comm_of (hUp true), conjBy_comm_of (hUp false)]

/-- Independent recorded corrections commute whenever their data operators commute. -/
theorem corrected_commute {dim r s : Nat} (hrs : r ≠ s) (A B : Square dim)
    (hAB : A * B = B * A) (hAs : CommutesAt A s) (hBr : CommutesAt B r)
    (ρ : DensityMat dim) :
    corrected A r (corrected B s ρ) = corrected B s (corrected A r ρ) := by
  have hLA := corrected_resourceLocal A B hAB hAs.proj
  have hLP : ∀ b, ResourceLocal (BaseUCom.proj r dim b) (corrected B s) := by
    intro b
    apply corrected_resourceLocal _ B (hBr.proj b).symm
    intro b'
    exact pad_u_disjoint_comm' dim r s _ _ hrs
  change ∀ σ, conjBy A (corrected B s σ) = corrected B s (conjBy A σ) at hLA
  change ∀ b σ, conjBy (BaseUCom.proj r dim b) (corrected B s σ) =
    corrected B s (conjBy (BaseUCom.proj r dim b) σ) at hLP
  change conjBy A (conjBy (BaseUCom.proj r dim true) (corrected B s ρ)) +
      conjBy (BaseUCom.proj r dim false) (corrected B s ρ) = _
  rw [hLP true, hLP false, hLA, ← corrected_additive]
  rfl

/-- No ideal preparation or branch equation is assumed: both were proved on the actual
T-preparation operator and are specialized here using only resource separation. -/
theorem recorded_t_channel {dim A r0 r1 : Nat} (hA : A < dim)
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr01 : r0 ≠ r1) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hcA : CommutesAt C A) (hc0 : CommutesAt C r0) (hc1 : CommutesAt C r1)
    (ρ : DensityMat dim) (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    corrected C r1 (corrected (rotOf (Real.pi / 4) C) r0
      (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (recorded r0 (fun b ↦ projHalf (pad_u dim A σz * C) b)
          (conjBy (pad_u dim A prepT) ρ)))) =
      conjBy (rotOf (Real.pi / 8) C)
        (mixOn dim r0 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
          (conjBy (pad_u dim A prepY) ρ))) := by
  have hz0 : CommutesAt (pad_u dim A σz) r0 :=
    fun V ↦ pad_u_disjoint_comm' dim A r0 σz V hA0
  have hz1 : CommutesAt (pad_u dim A σz) r1 :=
    fun V ↦ pad_u_disjoint_comm' dim A r1 σz V hA1
  have hx0 : CommutesAt (pad_u dim A σx) r0 :=
    fun V ↦ pad_u_disjoint_comm' dim A r0 σx V hA0
  have hx1 : CommutesAt (pad_u dim A σx) r1 :=
    fun V ↦ pad_u_disjoint_comm' dim A r1 σx V hA1
  have hP00 : ∀ b, CommutesAt (projHalf (pad_u dim A σz * C) b) r0 := by
    intro b; rw [projHalf_eq_halfProj]; exact (hz0.mul hc0).halfProj _
  have hP01 : ∀ b, CommutesAt (projHalf (pad_u dim A σz * C) b) r1 := by
    intro b; rw [projHalf_eq_halfProj]; exact (hz1.mul hc1).halfProj _
  have hP10 : ∀ b, CommutesAt (projHalf (pad_u dim A σx) b) r0 := by
    intro b; rw [projHalf_eq_halfProj]; exact hx0.halfProj _
  have hP11 : ∀ b, CommutesAt (projHalf (pad_u dim A σx) b) r1 := by
    intro b; rw [projHalf_eq_halfProj]; exact hx1.halfProj _
  have hT0 := suppAt_conjBy (pad_u dim A prepT) (pad_comm_proj dim A r0 hA0 prepT false) h0
  have hT1 := suppAt_conjBy (pad_u dim A prepT) (pad_comm_proj dim A r1 hA1 prepT false) h1
  apply recorded_four_branches_junk hr0 hr1 hr01
    (rotOf (Real.pi / 4) C) C (rotOf (Real.pi / 8) C) _ _
    (hc0.rotOf _) (hc1.rotOf _) hc0 hc1 (hc0.rotOf _) (hc1.rotOf _)
    hP00 hP01 hP10 hP11 _ _ hT0 hT1
  intro b b'
  exact corrected_branch_channel_swapped dim A hA C hC (hcA σz) (hcA σx) b b' ρ

/-- The T-reference channel uses only the ancilla and its records, so a data operator
commuting with these resources moves through it. -/
theorem t_reference_commutes {dim A r0 r1 : Nat} (U : Square dim)
    (huA : CommutesAt U A) (hu0 : CommutesAt U r0) (hu1 : CommutesAt U r1)
    (ρ : DensityMat dim) :
    conjBy U (mixOn dim r0 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
      (conjBy (pad_u dim A prepY) ρ))) =
      mixOn dim r0 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (conjBy (pad_u dim A prepY) (conjBy U ρ))) := by
  have hp : ∀ b, U * projHalf (pad_u dim A σx) b = projHalf (pad_u dim A σx) b * U := by
    intro b
    simp only [projHalf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, huA σx]
  simp only [mixOn_conjBy, recorded, conjBy_smul_arg, conjBy_add,
    conjBy_comm_of (hu0 σx), conjBy_comm_of (hu1 σx), conjBy_comm_of (huA prepY),
    conjBy_comm_of (hp true), conjBy_comm_of (hp false)]

theorem recorded_t_channel_with_junk {dim A r0 r1 : Nat} (hA : A < dim)
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr01 : r0 ≠ r1) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hcA : CommutesAt C A) (hc0 : CommutesAt C r0) (hc1 : CommutesAt C r1)
    (ρ : DensityMat dim) (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    corrected C r1 (corrected (rotOf (Real.pi / 4) C) r0
      (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (recorded r0 (fun b ↦ projHalf (pad_u dim A σz * C) b)
          (conjBy (pad_u dim A prepT) ρ)))) =
      mixOn dim r0 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (conjBy (pad_u dim A prepY) (conjBy (rotOf (Real.pi / 8) C) ρ))) := by
  rw [recorded_t_channel hA hr0 hr1 hr01 hA0 hA1 C hC hcA hc0 hc1 ρ h0 h1]
  exact t_reference_commutes _ (hcA.rotOf _) (hc0.rotOf _) (hc1.rotOf _) ρ

/-- The production order applies the second-record Pauli frame before the first-record
quarter correction. Their commutation is proved explicitly here. -/
theorem recorded_t_channel_actual_order {dim A r0 r1 : Nat} (hA : A < dim)
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr01 : r0 ≠ r1) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hcA : CommutesAt C A) (hc0 : CommutesAt C r0) (hc1 : CommutesAt C r1)
    (ρ : DensityMat dim) (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    corrected (rotOf (Real.pi / 4) C) r0 (corrected C r1
      (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (recorded r0 (fun b ↦ projHalf (pad_u dim A σz * C) b)
          (conjBy (pad_u dim A prepT) ρ)))) =
      conjBy (rotOf (Real.pi / 8) C)
        (mixOn dim r0 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
          (conjBy (pad_u dim A prepY) ρ))) := by
  rw [corrected_commute hr01 _ C (self_comm_rotOf C _).symm (hc1.rotOf _) hc0]
  exact recorded_t_channel hA hr0 hr1 hr01 hA0 hA1 C hC hcA hc0 hc1 ρ h0 h1

#verify_clean FormalRV.QParamPPM.GenericTChannel.recorded_t_channel
#verify_clean FormalRV.QParamPPM.GenericTChannel.recorded_t_channel_with_junk
#verify_clean FormalRV.QParamPPM.GenericTChannel.recorded_t_channel_actual_order

end FormalRV.QParamPPM.GenericTChannel
