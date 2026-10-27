import FormalRV.QParamPPM.T.TCompiledComposition
import FormalRV.QParamPPM.T.TActualPrefix

/-!
# The actual arbitrary-Pauli T injection channel

The prefix and both conditional/negative quarter commands are the emitted production
commands. Only bounds, resource separation, and initial clean records are assumed.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericTProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamPPM.PauliProductResources FormalRV.QParamPPM.TActualPrefix
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule

noncomputable def positiveCommand (dim A B M ar a0 a1 br b0 b1 : Nat)
    (P : PauliProduct) (F : BaseCom dim) : BaseCom dim :=
  Com.useq (prefixCom dim A M ar a0 a1 P F)
    (Com.meas a0 (quarterCommand dim B M br b0 b1 P F) Com.cskip)

noncomputable def positiveJ (dim A ar a0 a1 B br b0 b1 : Nat) :
    DensityMat dim → DensityMat dim :=
  conditionalJ a0 (qrJunk dim B br b0 b1) ∘ qrJunk dim A ar a0 a1

/-- The conditional quarter consumes only fresh records; the syndrome wire is restored by
each actual measurement. The rotation ancillas themselves need not start clean. -/
theorem positive_channel (dim A B M ar a0 a1 br b0 b1 : Nat) (P : PauliProduct)
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hsep : ∀ w ∈ [A, B, M, ar, a0, a1, br, b0, b1], w ∉ P.map PFactor.qubit)
    (hfresh : List.Disjoint [M, br, b0, b1] [A, ar, a0, a1])
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M, ar, a0, a1, br, b0, b1] ρ) :
    c_eval (positiveCommand dim A B M ar a0 a1 br b0 b1 P F) ρ =
      positiveJ dim A ar a0 a1 B br b0 b1
        (conjBy (rotOf (Real.pi / 8) (paulis dim P)) ρ) := by
  have hq : ∀ σ, CleanOn dim [M, br, b0, b1] σ →
      c_eval (quarterCommand dim B M br b0 b1 P F) σ =
        qrJunk dim B br b0 b1 (conjBy (rotOf (Real.pi / 4) (paulis dim P)) σ) := by
    intro σ hσ
    exact quarterCommand_channel dim B M br b0 b1 P hb hd hv
      (hsep B (by simp)) (hsep M (by simp)) (hsep br (by simp))
      (hsep b0 (by simp)) (hsep b1 (by simp)) F hF σ hσ
  have hnext : CleanOn dim [M, br, b0, b1]
      (c_eval (prefixCom dim A M ar a0 a1 P F) ρ) := by
    intro w hw
    have hwv : w < dim := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hb.m_lt
      · exact hb.rr_lt
      · exact hb.r0_lt
      · exact hb.r1_lt
    have hwS : w ∈ [A, B, M, ar, a0, a1, br, b0, b1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    have hwρ : w ∈ [M, ar, a0, a1, br, b0, b1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    have hnot : w ∉ [A, ar, a0, a1] := List.disjoint_left.mp hfresh hw
    exact prefix_preserves_clean dim A M ar a0 a1 w P ha hd hv
      (hsep A (by simp)) (hsep M (by simp)) (hsep a0 (by simp)) (hsep a1 (by simp))
      hwv (hsep w hwS) (fun he ↦ hnot (by simp [he]))
      (fun he ↦ hnot (by simp [he])) (fun he ↦ hnot (by simp [he]))
      (fun he ↦ hnot (by simp [he])) F hF ρ (hρ M (by simp)) (hρ w hwρ)
  have hguard : a0 ∉ [M, br, b0, b1] := by
    intro h
    exact List.disjoint_left.mp hfresh h (by simp)
  have hp := prefix_channel dim A M ar a0 a1 P ha hd hv
    (hsep A (by simp)) (hsep M (by simp)) (hsep a0 (by simp)) (hsep a1 (by simp))
    F hF ρ (hρ M (by simp))
  apply TCompiledComposition.positive ha.a_lt ha.rr_lt ha.r0_lt ha.r1_lt
    ha.arr ha.ar0 ha.ar1 ha.rr0 ha.rr1 ha.r01 (paulis dim P) (paulis_squared dim P hd hv)
    (fun N ↦ paulis_comm_resource dim A P (hsep A (by simp)) N)
    (fun N ↦ paulis_comm_resource dim ar P (hsep ar (by simp)) N)
    (fun N ↦ paulis_comm_resource dim a0 P (hsep a0 (by simp)) N)
    (fun N ↦ paulis_comm_resource dim a1 P (hsep a1 (by simp)) N)
    _ _ _ hq hguard ρ (hρ ar (by simp)) (hρ a0 (by simp)) (hρ a1 (by simp)) _ hnext
  simpa only [GenericTChannel.projHalf_eq_halfProj, jointProj, projX] using hp

theorem negativeQuarter_channel (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hsep : ∀ w ∈ [A, M, rr, r0, r1], w ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M, rr, r0, r1] ρ) :
    c_eval (Com.useq (quarterCommand dim A M rr r0 r1 P F) F) ρ =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) (paulis dim P)) ρ) := by
  rw [c_eval_useq_rw, hF, quarterCommand_reduced dim A M rr r0 r1 P hr hd hv
    (hsep A (by simp)) (hsep M (by simp)) (hsep r0 (by simp)) (hsep r1 (by simp))
    F hF ρ (hρ M (by simp))]
  exact quarterReduced_negative_eq_junk hr.a_lt hr.rr_lt hr.r0_lt hr.r1_lt
    hr.arr hr.ar0 hr.ar1 hr.rr0 hr.rr1 hr.r01 (paulis dim P) (paulis_squared dim P hd hv)
    (fun N ↦ paulis_comm_resource dim A P (hsep A (by simp)) N)
    (fun N ↦ paulis_comm_resource dim rr P (hsep rr (by simp)) N)
    (fun N ↦ paulis_comm_resource dim r0 P (hsep r0 (by simp)) N)
    (fun N ↦ paulis_comm_resource dim r1 P (hsep r1 (by simp)) N)
    ρ (hρ rr (by simp)) (hρ r0 (by simp)) (hρ r1 (by simp))

#verify_clean FormalRV.QParamPPM.GenericTProduction.positive_channel
#verify_clean FormalRV.QParamPPM.GenericTProduction.negativeQuarter_channel

end FormalRV.QParamPPM.GenericTProduction

