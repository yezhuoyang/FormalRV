import FormalRV.QParamPPM.Quarter.GenericQuarterProduction
import FormalRV.QParamSpecPPM.Capsules.GenericRotationAllocation
import FormalRV.QParamSpecPPM.Capsules.GenericFrameCapsule

/-!
# Checked arbitrary-axis quarter-rotation capsule

The actual symbolic allocator, the mixed-Pauli measured circuit, and the existing four-branch
proof meet here. Both software frames and the negative sign's final frame are applied before
the certificate boundary. The resource map is the pre-existing `qrJunk`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericQuarterCapsule

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.Descent.AngleDepth FormalRV.PauliRotation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamSpecPPM.FrameDictionary FormalRV.QParamSpecPPM.GenericFrameCapsule
open FormalRV.QParamSpecPPM.GenericRotationAllocation FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation

theorem paulis_ground (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab off : GExpr) (P : List PFactorS) :
    paulis dim (groundAxis ab off aenv env P) = frameMatrix aenv dim env ab off P := by
  simp only [paulis, groundAxis, frameMatrix, List.map_map, Function.comp_def]

theorem ground_data (aenv : ArrEnv) (env : VarEnv) (ab off : GExpr) (P : List PFactorS)
    (hq : ∀ f ∈ P, f.reg = .q) :
    groundAxis ab off aenv env P =
      P.map (fun f ↦ (⟨off.eval env aenv + f.qubit.eval env aenv, f.kind⟩ : PFactor)) := by
  apply List.map_congr_left
  intro f hf
  simp [wireOf, hq f hf, nexpr_eval]

theorem quarterCom_eq (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (P : List PFactorS) :
    quarterCom cfg st aenv dim env site P =
      quarterCommand dim (cfg.ancBase.eval env aenv + site.eval env aenv)
        (cfg.measAnc.eval env aenv) (cfg.mBase.eval env aenv + st.base.eval env aenv)
        (cfg.mBase.eval env aenv + (st.base.eval env aenv + 1))
        (cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1))
        (groundAxis cfg.ancBase cfg.dataOff aenv env P)
        (frameCom aenv dim env cfg.ancBase cfg.dataOff P) := by
  simp [quarterCom, quarterCommand, groundAxis, List.map_append, wireOf, nexpr_eval]

theorem ideal_quarter (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab off : GExpr)
    (r : RotSym) (he : r.exp.eval env aenv = 2)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (off.eval env aenv) [r] ρ =
      conjBy (rotOf (if r.neg then -(Real.pi / 4) else Real.pi / 4)
        (paulis dim (groundAxis ab off aenv env r.axis))) ρ := by
  rw [idealRotation_data aenv dim env ab _ r hq hd hv, ← frameMatrix_offset,
    ← paulis_ground]
  simp only [RotN.theta, RotSym.eval, RAngleN.val, he]
  norm_num only [pow_succ, pow_zero, one_mul]

section

variable (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (site : GExpr)

local notation "A" => cfg.ancBase.eval env aenv + site.eval env aenv
local notation "M" => cfg.measAnc.eval env aenv
local notation "rr" => cfg.mBase.eval env aenv + st.base.eval env aenv
local notation "r₀" => cfg.mBase.eval env aenv + (st.base.eval env aenv + 1)
local notation "r₁" => cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1)

noncomputable def signedQuarter (r : RotSym) : BaseCom dim :=
  if r.neg then Com.useq (quarterCom cfg st aenv dim env site r.axis)
    (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis)
  else quarterCom cfg st aenv dim env site r.axis

/-- This capsule's premises are parameter-index bounds, disjointness, and the explicit clean
resource pool. The quantum correctness of the emitted gadgets is fully discharged. -/
theorem quarter (r : RotSym) (he : r.exp.eval env aenv = 2)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, cfg.dataOff.eval env aenv + f.qubit.eval env aenv < dim)
    (hres : Resources dim A M rr r₀ r₁)
    (hsep : ∀ w ∈ [A, M, rr, r₀, r₁],
      w ∉ r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) [r]
      [M, rr, r₀, r₁] (signedQuarter cfg st aenv dim env site r)
      (qrJunk dim A rr r₀ r₁) 0 := by
  let P := groundAxis cfg.ancBase cfg.dataOff aenv env r.axis
  let F := frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis
  have hP := ground_data aenv env cfg.ancBase cfg.dataOff r.axis hq
  have hPd : (P.map PFactor.qubit).Nodup := by
    simpa only [P, hP, List.map_map, Function.comp_def] using! hd
  have hPv : ∀ f ∈ P, f.qubit < dim := by
    intro f hf
    rw [show P = _ from hP] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hv g hg
  have hS : ∀ w ∈ [A, M, rr, r₀, r₁], w ∉ P.map PFactor.qubit := by
    intro w hw
    simpa only [P, hP, List.map_map, Function.comp_def] using! hsep w hw
  have hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ := by
    intro ρ
    simpa only [F, P, paulis_ground, conjBy] using!
      frameCom_channel aenv dim env cfg.ancBase cfg.dataOff r.axis ρ
  apply BuiltinRotationCapsules.exact_single
  intro ρ hρ
  rw [ideal_quarter aenv dim env cfg.ancBase cfg.dataOff r he hq hd hv]
  cases hn : r.neg with
  | false =>
    simp only [signedQuarter, hn, Bool.false_eq_true, ite_false, quarterCom_eq]
    exact quarterCommand_channel dim A M rr r₀ r₁ P hres hPd hPv
      (hS A (by simp)) (hS M (by simp)) (hS rr (by simp))
      (hS r₀ (by simp)) (hS r₁ (by simp)) F hF ρ hρ
  | true =>
    simp only [signedQuarter, hn, ite_true, quarterCom_eq, c_eval_useq]
    rw [hF, quarterCommand_reduced dim A M rr r₀ r₁ P hres hPd hPv
      (hS A (by simp)) (hS M (by simp)) (hS r₀ (by simp)) (hS r₁ (by simp)) F hF ρ
      (hρ M (by simp))]
    exact quarterReduced_negative_eq_junk hres.a_lt hres.rr_lt hres.r0_lt hres.r1_lt
      hres.arr hres.ar0 hres.ar1 hres.rr0 hres.rr1 hres.r01 (paulis dim P)
      (paulis_squared dim P hPd hPv)
      (fun N ↦ paulis_comm_resource dim A P (hS A (by simp)) N)
      (fun N ↦ paulis_comm_resource dim rr P (hS rr (by simp)) N)
      (fun N ↦ paulis_comm_resource dim r₀ P (hS r₀ (by simp)) N)
      (fun N ↦ paulis_comm_resource dim r₁ P (hS r₁ (by simp)) N)
      ρ (hρ rr (by simp)) (hρ r₀ (by simp)) (hρ r₁ (by simp))

/-- The certificate's command is the actual compiled rotation, for every symbolic placement. -/
theorem quarter_allocated (r : RotSym) (hc : closedE r.exp = true)
    (he : r.exp.eval [] [] = 2) :
    AllocatedAs cfg st (TInjectionPin.quarterCursor cfg st 0 1) aenv dim env
      (rotToPPM site r) (signedQuarter cfg st aenv dim env site r) := by
  rw [show rotToPPM site r = quarterRot site 0 1 r by simp [rotToPPM, hc, he]]
  exact quarter_signed_allocated cfg st aenv dim env site 0 1 r (by decide)

end

#verify_clean FormalRV.QParamSpecPPM.GenericQuarterCapsule.ideal_quarter
#verify_clean FormalRV.QParamSpecPPM.GenericQuarterCapsule.quarter
#verify_clean FormalRV.QParamSpecPPM.GenericQuarterCapsule.quarter_allocated

end FormalRV.QParamSpecPPM.GenericQuarterCapsule
