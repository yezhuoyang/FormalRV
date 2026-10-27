import FormalRV.QParamPPM.T.GenericTProduction
import FormalRV.QParamPPM.T.TResourceComposition

/-!
# The negative T injection's actual final quarter

Freshness and locality are derived from the two resource maps already proved for positive T.
The final quarter consumes its own three fresh records and applies its software frame locally.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericTProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamPPM.PauliProductResources FormalRV.QParamPPM.TResourceComposition
open FormalRV.QParamSpecPPM.Junk

noncomputable def negativeCommand (dim A B C M ar a0 a1 br b0 b1 cr c0 c1 : Nat)
    (P : PauliProduct) (F : BaseCom dim) : BaseCom dim :=
  Com.useq (positiveCommand dim A B M ar a0 a1 br b0 b1 P F)
    (Com.useq (quarterCommand dim C M cr c0 c1 P F) F)

noncomputable def negativeJ (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat) :
    DensityMat dim → DensityMat dim :=
  qrJunk dim C cr c0 c1 ∘ positiveJ dim A ar a0 a1 B br b0 b1

theorem negative_channel (dim A B C M ar a0 a1 br b0 b1 cr c0 c1 : Nat)
    (P : PauliProduct)
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hc : Resources dim C M cr c0 c1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hsep : ∀ w ∈ [A, B, C, M, ar, a0, a1, br, b0, b1, cr, c0, c1],
      w ∉ P.map PFactor.qubit)
    (hfresh : List.Disjoint [M, br, b0, b1] [A, ar, a0, a1])
    (hfutureA : List.Disjoint [M, cr, c0, c1] [A, ar, a0, a1])
    (hfutureB : List.Disjoint [M, cr, c0, c1] [B, br, b0, b1])
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim)
    (hρ : CleanOn dim [M, ar, a0, a1, br, b0, b1, cr, c0, c1] ρ) :
    c_eval (negativeCommand dim A B C M ar a0 a1 br b0 b1 cr c0 c1 P F) ρ =
      negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1
        (conjBy (rotOf (-(Real.pi / 8)) (paulis dim P)) ρ) := by
  have hsub : ∀ w ∈ [A, B, M, ar, a0, a1, br, b0, b1],
      w ∈ [A, B, C, M, ar, a0, a1, br, b0, b1, cr, c0, c1] := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto
  have hcleanPos : CleanOn dim [M, ar, a0, a1, br, b0, b1] ρ := by
    intro w hw
    apply hρ w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto
  have hp := positive_channel dim A B M ar a0 a1 br b0 b1 P ha hb hd hv
    (fun w hw ↦ hsep w (hsub w hw)) hfresh F hF ρ hcleanPos
  have hW : ∀ w ∈ [M, cr, c0, c1], w < dim := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hc.m_lt
    · exact hc.rr_lt
    · exact hc.r0_lt
    · exact hc.r1_lt
  have hrot : CleanOn dim [M, cr, c0, c1]
      (conjBy (rotOf (Real.pi / 8) (paulis dim P)) ρ) := by
    intro w hw
    have hwS : w ∈ [A, B, C, M, ar, a0, a1, br, b0, b1, cr, c0, c1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    have hwρ : w ∈ [M, ar, a0, a1, br, b0, b1, cr, c0, c1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    have hcw : CommutesAt (paulis dim P) w :=
      fun N ↦ paulis_comm_resource dim w P (hsep w hwS) N
    exact suppAt_conjBy _ ((hcw.rotOf _).proj false) (hρ w hwρ)
  have hnext : CleanOn dim [M, cr, c0, c1]
      (c_eval (positiveCommand dim A B M ar a0 a1 br b0 b1 P F) ρ) := by
    rw [hp]
    exact positive_preserves_clean ha.r0_lt hb.r0_lt hW
      (fun _ hw ↦ List.disjoint_left.mp hfutureA hw)
      (fun _ hw ↦ List.disjoint_left.mp hfutureB hw) hrot
  have hU (w : Nat) (hw : w ∈ [A, B, C, M, ar, a0, a1, br, b0, b1, cr, c0, c1]) :
      CommutesAt (rotOf (-(Real.pi / 4)) (paulis dim P)) w :=
    (show CommutesAt (paulis dim P) w from
      fun N ↦ paulis_comm_resource dim w P (hsep w hw) N).rotOf _
  have hl := positive_resourceLocal (rotOf (-(Real.pi / 4)) (paulis dim P))
    (hU A (by simp)) (hU ar (by simp)) (hU a0 (by simp)) (hU a1 (by simp))
    (hU B (by simp)) (hU br (by simp)) (hU b0 (by simp)) (hU b1 (by simp))
  apply TCompiledComposition.negative (paulis dim P) (paulis_squared dim P hd hv)
    _ _ _ _ ?_ hl ρ hp hnext
  intro σ hσ
  apply negativeQuarter_channel dim C M cr c0 c1 P hc hd hv ?_ F hF σ hσ
  intro w hw
  apply hsep w
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  tauto

#verify_clean FormalRV.QParamPPM.GenericTProduction.negative_channel

end FormalRV.QParamPPM.GenericTProduction
