import FormalRV.QParamSpecPPM.Capsules.GenericQuarterCapsule
import FormalRV.QParamSpecPPM.GateDictionary.FrameResourceSupport
import FormalRV.QParamSpecPPM.Capsules.QuarterFrameClosure

/-!
# Resource support for the arbitrary-axis quarter capsule

This module proves resource support for the checked arbitrary-axis quarter capsule: `frame_commutes`,
`ideal_preserves_clean`, `ideal_commutes_junk`, `exact_channel` and `quarter_preserves_clean`. All
hypotheses concern evaluated wire addresses; no enclosing compiled-channel equation is assumed.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericQuarterSupport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.FrameDictionary FormalRV.QParamSpecPPM.GenericFrameCapsule
open FormalRV.QParamSpecPPM.PendingApproximation
open scoped Matrix.Norms.L2Operator

theorem frame_commutes (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q)
    (w : Nat) (hw : w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)) :
    CommutesAt (frameMatrix aenv dim env ab off r.axis) w := by
  apply frameMatrix_commutesAt
  intro f hf he
  apply hw
  apply List.mem_map.mpr
  refine ⟨f, hf, ?_⟩
  simpa only [ToCirc.wireOf, hq f hf, nexpr_eval] using! he

theorem ideal_preserves_clean (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (W : List Nat)
    (hW : ∀ w ∈ W, w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (idealRotations dim env aenv (off.eval env aenv) [r] ρ) := by
  rw [idealRotation_data aenv dim env ab _ r hq hd hv, ← frameMatrix_offset]
  intro w hw
  exact suppAt_conjBy _ (((frame_commutes aenv dim env ab off r hq w (hW w hw)).rotOf _).proj false)
    (hρ w hw)

theorem ideal_commutes_junk (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (A rr r0 r1 : Nat)
    (hW : ∀ w ∈ [A, rr, r0, r1],
      w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (off.eval env aenv) [r] (qrJunk dim A rr r0 r1 ρ) =
      qrJunk dim A rr r0 r1 (idealRotations dim env aenv (off.eval env aenv) [r] ρ) := by
  rw [idealRotation_data aenv dim env ab _ r hq hd hv,
    idealRotation_data aenv dim env ab _ r hq hd hv, ← frameMatrix_offset]
  exact GenericQuarterChannel.qrJunk_resourceLocal _
    ((frame_commutes aenv dim env ab off r hq A (hW A (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq rr (hW rr (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq r0 (hW r0 (by simp))).rotOf _)
    ((frame_commutes aenv dim env ab off r hq r1 (hW r1 (by simp))).rotOf _) ρ

theorem exact_channel {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {r : RotSym} {W : List Nat} {C : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (h : FlushCertificate.Certificate dim env aenv off [r] W C J 0)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    c_eval C ρ = J (idealRotations dim env aenv off [r] ρ) := by
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa only [zero_mul] using! h.sound ρ hρ) (norm_nonneg _)))

/-- The shared syndrome may remain in the future pool. Only the four consumed private wires
and the data-axis wires are excluded from that pool. -/
theorem quarter_preserves_clean (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (A rr r0 r1 : Nat) (W V : List Nat) (C : BaseCom dim)
    (h : FlushCertificate.Certificate dim env aenv (off.eval env aenv) [r] W C
      (qrJunk dim A rr r0 r1) 0) (h0 : r0 < dim)
    (hfresh : ∀ w ∈ V, w < dim ∧ w ≠ A ∧ w ≠ rr ∧ w ≠ r0 ∧ w ≠ r1)
    (haxis : ∀ w ∈ V,
      w ∉ r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv))
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) (hV : CleanOn dim V ρ) :
    CleanOn dim V (c_eval C ρ) := by
  rw [exact_channel h ρ hρ]
  exact qrJunk_keeps_clean h0 hfresh _
    (ideal_preserves_clean aenv dim env ab off r hq hd hv V haxis ρ hV)

#verify_clean FormalRV.QParamSpecPPM.GenericQuarterSupport.ideal_preserves_clean
#verify_clean FormalRV.QParamSpecPPM.GenericQuarterSupport.ideal_commutes_junk
#verify_clean FormalRV.QParamSpecPPM.GenericQuarterSupport.quarter_preserves_clean

end FormalRV.QParamSpecPPM.GenericQuarterSupport
