import FormalRV.QParamSpecPPM.Capsules.GenericTCapsule
import FormalRV.QParamSpecPPM.Capsules.GenericQuarterSupport
import FormalRV.QParamPPM.T.TResourceComposition

/-!
# T-injection support at an exact local boundary

This module proves T-injection support at an exact local boundary: `ideal_commutes_positive`,
`ideal_commutes_negative`, `positive_preserves` and `negative_preserves`. Freshness and locality are
derived from the actual T resource map, so larger runs need no enclosing channel assumption.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericTSupport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.FrameDictionary FormalRV.QParamSpecPPM.GenericFrameCapsule
open FormalRV.QParamSpecPPM.GenericQuarterSupport FormalRV.QParamSpecPPM.TFrameClosure
open FormalRV.QParamPPM.GenericTProduction (positiveJ)
open FormalRV.QParamPPM.TResourceComposition

section

variable (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab off : GExpr) (r : RotSym)
variable (hq : ∀ f ∈ r.axis, f.reg = .q)
variable (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
variable (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
variable (A ar a0 a1 B br b0 b1 : Nat)

include ab hq hd hv

theorem ideal_commutes_positive
    (hW : ∀ w ∈ [A, ar, a0, a1, B, br, b0, b1],
      w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (off.eval env aenv) [r]
      (positiveJ dim A ar a0 a1 B br b0 b1 ρ) =
    positiveJ dim A ar a0 a1 B br b0 b1
      (idealRotations dim env aenv (off.eval env aenv) [r] ρ) := by
  rw [idealRotation_data aenv dim env ab _ r hq hd hv,
    idealRotation_data aenv dim env ab _ r hq hd hv, ← frameMatrix_offset]
  exact positive_resourceLocal _
    ((frame_commutes aenv dim env ab off r hq A (hW A (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq ar (hW ar (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq a0 (hW a0 (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq a1 (hW a1 (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq B (hW B (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq br (hW br (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq b0 (hW b0 (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq b1 (hW b1 (by simp))).rotOf _) ρ

theorem ideal_commutes_negative (C cr c0 c1 : Nat)
    (hW : ∀ w ∈ [A, ar, a0, a1, B, br, b0, b1, C, cr, c0, c1],
      w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (off.eval env aenv) [r]
      (negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 ρ) =
    negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1
      (idealRotations dim env aenv (off.eval env aenv) [r] ρ) := by
  change idealRotations dim env aenv (off.eval env aenv) [r]
    (qrJunk dim C cr c0 c1 (positiveJ dim A ar a0 a1 B br b0 b1 ρ)) = _
  rw [ideal_commutes_junk aenv dim env ab off r hq hd hv C cr c0 c1
    (fun w hw ↦ hW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)),
    ideal_commutes_positive aenv dim env ab off r hq hd hv A ar a0 a1 B br b0 b1
    (fun w hw ↦ hW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto))]
  rfl

theorem positive_preserves (W V : List Nat) (Cp : BaseCom dim)
    (h : FlushCertificate.Certificate dim env aenv (off.eval env aenv) [r] W Cp
      (positiveJ dim A ar a0 a1 B br b0 b1) 0)
    (ha0 : a0 < dim) (hb0 : b0 < dim) (hV : ∀ w ∈ V, w < dim)
    (hfreshA : ∀ w ∈ V, w ∉ [A, ar, a0, a1])
    (hfreshB : ∀ w ∈ V, w ∉ [B, br, b0, b1])
    (haxis : ∀ w ∈ V, w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) (hclean : CleanOn dim V ρ) :
    CleanOn dim V (c_eval Cp ρ) := by
  rw [exact_channel h ρ hρ]
  exact positive_preserves_clean ha0 hb0 hV hfreshA hfreshB
    (ideal_preserves_clean aenv dim env ab off r hq hd hv V haxis ρ hclean)

theorem negative_preserves (C cr c0 c1 : Nat) (W V : List Nat) (Cp : BaseCom dim)
    (h : FlushCertificate.Certificate dim env aenv (off.eval env aenv) [r] W Cp
      (negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1) 0)
    (ha0 : a0 < dim) (hb0 : b0 < dim) (hc0 : c0 < dim) (hV : ∀ w ∈ V, w < dim)
    (hfreshA : ∀ w ∈ V, w ∉ [A, ar, a0, a1])
    (hfreshB : ∀ w ∈ V, w ∉ [B, br, b0, b1])
    (hfreshC : ∀ w ∈ V, w ∉ [C, cr, c0, c1])
    (haxis : ∀ w ∈ V, w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) (hclean : CleanOn dim V ρ) :
    CleanOn dim V (c_eval Cp ρ) := by
  rw [exact_channel h ρ hρ]
  exact negative_preserves_clean ha0 hb0 hc0 hV hfreshA hfreshB hfreshC
    (ideal_preserves_clean aenv dim env ab off r hq hd hv V haxis ρ hclean)

end

#verify_clean FormalRV.QParamSpecPPM.GenericTSupport.ideal_commutes_positive
#verify_clean FormalRV.QParamSpecPPM.GenericTSupport.ideal_commutes_negative
#verify_clean FormalRV.QParamSpecPPM.GenericTSupport.positive_preserves
#verify_clean FormalRV.QParamSpecPPM.GenericTSupport.negative_preserves

end FormalRV.QParamSpecPPM.GenericTSupport
