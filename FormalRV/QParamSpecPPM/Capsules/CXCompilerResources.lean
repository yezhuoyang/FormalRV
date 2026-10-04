import FormalRV.QParamSpecPPM.Capsules.CXCompilerCertificate
import FormalRV.QParamSpecPPM.Capsules.TFrameClosure
import FormalRV.QParamPPM.TResourceComposition

/-! Retained-data closure and future-pool support for the actual CX resource channel. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CXCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.QuarterFrameClosure
open FormalRV.QParamSpecPPM.TFrameClosure FormalRV.QParamPPM.TResourceComposition
open FormalRV.QParamSpecPPM.PendingApproximation

theorem Valid.private_disjoint {cfg : Placement} {st : Cursor} {env : VarEnv} {aenv : ArrEnv}
    {dim : Nat} {site c t : GExpr} (h : Valid cfg st env aenv dim site c t)
    (i j : Nat) (hi : i < 3) (hj : j < 3) (hij : i < j) :
    List.Disjoint (privateWires cfg st env aenv site j) (privateWires cfg st env aenv site i) := by
  intro w hw
  rcases List.mem_cons.mp hw with hw | hw
  · subst w
    exact h.ancilla_fresh i hi j hj hij
  · exact h.future i hi j hj hij w (List.mem_cons_of_mem _ hw)

theorem leafJunk_preserves (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) (k : Nat) (h0 : record cfg st env aenv k 1 < dim)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ w ∈ W, w ∉ privateWires cfg st env aenv site k)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (leafJunk cfg st env aenv dim site k ρ) := by
  apply qrJunk_keeps_clean h0 ?_ ρ hρ
  intro w hw
  refine ⟨hW w hw, ?_⟩
  simpa only [privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] using hs w hw

theorem junk_preserves (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ k < 3, ∀ w ∈ W, w ∉ privateWires cfg st env aenv site k)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (junk cfg st env aenv dim site ρ) := by
  exact leafJunk_preserves cfg st env aenv dim site 2 (h.resources 2 (by decide)).r0_lt W hW
    (hs 2 (by decide)) _
    (leafJunk_preserves cfg st env aenv dim site 1 (h.resources 1 (by decide)).r0_lt W hW
      (hs 1 (by decide)) _
      (leafJunk_preserves cfg st env aenv dim site 0 (h.resources 0 (by decide)).r0_lt W hW
        (hs 0 (by decide)) ρ hρ))

theorem junk_resourceLocal (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) (U : Square dim)
    (hU : ∀ k < 3, ∀ w ∈ privateWires cfg st env aenv site k, CommutesAt U w) :
    ResourceLocal U (junk cfg st env aenv dim site) := by
  have hi (k : Nat) (hk : k < 3) : ResourceLocal U (leafJunk cfg st env aenv dim site k) := by
    apply FormalRV.QParamPPM.GenericQuarterChannel.qrJunk_resourceLocal U
    all_goals apply hU k hk; simp [privateWires]
  exact resourceLocal_comp U _ _ (resourceLocal_comp U _ _ (hi 0 (by decide)) (hi 1 (by decide)))
    (hi 2 (by decide))

theorem frame_closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (data : List Nat)
    (hd : ∀ k < 3, ∀ w ∈ privateWires cfg st env aenv site k, w ∉ data) :
    FrameClosedOn dim data (clean cfg st env aenv) (junk cfg st env aenv dim site) := by
  have hf (k : Nat) (hk : k < 3) : FrameClosedOn dim data [record cfg st env aenv k 0]
      (leafJunk cfg st env aenv dim site k) := by
    have hr := h.resources k hk
    exact quarter_frameClosed dim _ _ _ _ hr.a_lt hr.rr_lt hr.r0_lt hr.r1_lt
      hr.arr (Ne.symm hr.ar1) data _ (hd k hk) (by simp)
  have hc (k : Nat) (hk : k < 3) (ρ : DensityMat dim)
      (hρ : CleanOn dim (clean cfg st env aenv) ρ) :
      CleanOn dim [record cfg st env aenv k 0] ρ := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact clean_sub cfg st env aenv k hk ρ hρ _ (by simp [pool])
  have hp (i j : Nat) (hi : i < 3) (hj : j < 3) (hij : i < j)
      (ρ : DensityMat dim) (hρ : CleanOn dim [record cfg st env aenv j 0] ρ) :
      CleanOn dim [record cfg st env aenv j 0] (leafJunk cfg st env aenv dim site i ρ) := by
    apply leafJunk_preserves cfg st env aenv dim site i (h.resources i hi).r0_lt _ ?_ ?_ ρ hρ
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact (h.resources j hj).rr_lt
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact h.future i hi j hj hij _ (by simp [pool])
  have h01 := frameClosed_comp (hf 0 (by decide)) (hf 1 (by decide))
    (hc 0 (by decide)) (fun ρ hρ ↦ hp 0 1 (by decide) (by decide) (by decide) ρ (hc 1 (by decide) ρ hρ))
  exact frameClosed_comp h01 (hf 2 (by decide)) (fun _ hρ ↦ hρ)
    (fun ρ hρ ↦ hp 1 2 (by decide) (by decide) (by decide) _
      (hp 0 2 (by decide) (by decide) (by decide) ρ (hc 2 (by decide) ρ hρ)))

theorem lowering (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t) :
    LowersUpToJunkOn (clean cfg st env aenv) (command cfg st env aenv dim site c t)
      (Com.embedU (BaseUCom.CNOT (cfg.dataOff.eval env aenv + c.eval env aenv)
        (cfg.dataOff.eval env aenv + t.eval env aenv))) (junk cfg st env aenv dim site) :=
  approxLowersUpToJunkOn_zero_iff.mp (closed cfg st env aenv dim site c t h).sound

/-- A whole CX cell preserves any future clean pool outside its data operands and private
resources. This follows from the locally derived certificate, not an assumed CX lowering. -/
theorem command_preserves (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ k < 3, ∀ w ∈ W, w ∉ privateWires cfg st env aenv site k)
    (hc : ∀ w ∈ W, w ≠ cfg.dataOff.eval env aenv + c.eval env aenv)
    (ht : ∀ w ∈ W, w ≠ cfg.dataOff.eval env aenv + t.eval env aenv)
    (ρ : DensityMat dim) (hρ : CleanOn dim (clean cfg st env aenv) ρ) (hV : CleanOn dim W ρ) :
    CleanOn dim W (c_eval (command cfg st env aenv dim site c t) ρ) := by
  rw [lowering cfg st env aenv dim site c t h ρ hρ]
  apply junk_preserves cfg st env aenv dim site c t h W hW hs
  intro w hw
  apply suppAt_c_eval_of_fresh (hW w hw) _ ?_ (hV w hw)
  simp only [ComFresh, BaseUCom.CNOT, BaseUCom.is_fresh]
  exact ⟨hc w hw, ht w hw⟩

/-- The successful source compiler, actual target allocation, local proof tree, and exact
channel theorem agree on one symbolic CX program and one resource placement. -/
theorem compiled (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (c t : GExpr) (h : Valid cfg st env aenv dim (.lit 0) c t) :
    Circ.toQParamPPMAST (.CX c t) = some (axisBlock (.lit 0) c t) ∧
    AllocatedAs cfg st (stage cfg st 3) aenv dim env (axisBlock (.lit 0) c t)
      (command cfg st env aenv dim (.lit 0) c t) ∧
    LowersUpToJunkOn (clean cfg st env aenv) (command cfg st env aenv dim (.lit 0) c t)
      (Com.embedU (BaseUCom.CNOT (cfg.dataOff.eval env aenv + c.eval env aenv)
        (cfg.dataOff.eval env aenv + t.eval env aenv))) (junk cfg st env aenv dim (.lit 0)) :=
  ⟨source_compile c t, allocated cfg st env aenv dim (.lit 0) c t,
    lowering cfg st env aenv dim (.lit 0) c t h⟩

#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.junk_preserves
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.junk_resourceLocal
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.frame_closed
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.lowering
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.command_preserves
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.compiled
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.Valid.private_disjoint

end FormalRV.QParamSpecPPM.CXCompilerCertificate
