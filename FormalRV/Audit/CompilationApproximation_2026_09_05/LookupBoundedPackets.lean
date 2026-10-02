import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantitativeAllDepth
import FormalRV.QParamSpecPPM.RetainedFramePacket

/-! Reuse the all-depth recursive certificate through the saved coherent wrapper and
root program. The root Pauli frame uses its existing resource-free local certificate. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupBoundedPackets

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM ContextualAllocation ScopedGuardedPacket
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation QromLocalQuantumDrafts ClosedQromData LookupCallerData

theorem coherent (sf tf dim dataEnd D M ab mb d : Nat) (ae : ArrEnv) (env : VarEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (segment p)) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim) :
    ∃ (out : QParamPPMAST) (width : GExpr) (after : Cursor) (P S : BaseCom dim)
      (J : DensityMat dim → DensityMat dim) (K L B : ℝ) (guards : List Nat),
      ClosedBranchScoping.inlineAt targets (tf+1) (.lit 0) []
        (.call coherent_target.name (args p) MapExpr.idM) = some (out,width,[]) ∧
      Packet sources (sf+1) ⟨.lit ab,.lit mb,.lit M,.lit 0⟩ ⟨.lit 0,[]⟩ after ae dim env 0
        D M mb (mb+slots d (value p.width)) guards
        (.call coherent_source.name (args p) MapExpr.idM) out P S J 0 K L B ∧
      (∀ r ∈ guards, value p.cb ≤ r ∧ r < value p.cb+(2^d-1)) ∧
      B ≤ (576 : ℝ)^sites d (value p.width) := by
  obtain ⟨out,width,ho,hc,hw⟩ := QromAllDepthScoping.scoping targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl htf
  have cert := QromQuantitativeAllDepth.actual targets target_lookup d tf (segment p) hd
    (.lit 0) [] rfl htf out width ho
  obtain ⟨after,P,S,J,K,L,B,guards,pk,hc,he,hg,hB⟩ := cert sources sf dim dataEnd D M ab mb ae env
    ⟨.lit 0,[]⟩ source_lookup hsf rfl rfl hgeo
    (by simpa only [nexpr_eval,Nat.add_zero] using hda)
    (by simpa only [nexpr_eval,Nat.add_zero] using har)
    (by simpa only [nexpr_eval,Nat.add_zero] using hrm) hdim
  simp only [nexpr_eval,Nat.add_zero] at pk
  refine ⟨out,width,after,P,S,J,K,L,B,guards,?_,?_,hg,hB⟩
  · apply ClosedBranchScoping.call_id targets tf (.lit 0) width [] []
      coherent_target.name (args p) coherent_target out target_coherent rfl
    change ClosedBranchScoping.inlineAt targets tf (.lit 0) []
      (coherent_target.body.substEWithAvoid [] (coherent_target.params.zip (args p))) = _
    rw [target_body]
    exact ho
  · apply ScopedStructuralCall.guarded_packet (args p) source_coherent rfl
      (LookupCallerData.avoids_checked p)
      (LookupCallerData.forward sources source_lookup) (by change 1 ≤ sf; omega)
    rwa [source_body]

theorem program (sf tf dim dataEnd D M ab mb d : Nat) (ae : ArrEnv) (env : VarEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p)) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim) :
    ∃ (out : QParamPPMAST) (width : GExpr) (after : Cursor) (P S : BaseCom dim)
      (J : DensityMat dim → DensityMat dim) (K L B : ℝ) (guards : List Nat),
      ClosedBranchScoping.inlineCallsScoped targets (tf+2)
        (rootTarget.substEWithAvoid [] p.sigma) = some (out,width) ∧
      Packet sources (sf+2) ⟨.lit ab,.lit mb,.lit M,.lit 0⟩ ⟨.lit 0,[]⟩ after ae dim env 0
        D M mb (mb+slots d (value p.width)) guards (root.substE p.sigma) out P S J 0 K L B ∧
      (∀ r ∈ guards, value (rootParameters p).cb ≤ r ∧
        r < value (rootParameters p).cb+(2^d-1)) ∧
      B ≤ (576 : ℝ)^sites d (value p.width) := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg,hB⟩ := coherent sf tf dim dataEnd D M ab mb d
    ae env (rootParameters p) hd hsf htf hgeo hda har hrm hdim
  have hctl : value p.ctl < D := by
    have ht := hgeo.ctl_bound
    have hs := hgeo.public_start
    have he := hgeo.public_end
    change value p.ctl < dataEnd at ht
    omega
  have hp := ScopedGuardedPacket.of_plain (RetainedFramePacket.packet (.x p.ctl.1)
    sources (sf+1) ⟨.lit ab,.lit mb,.lit M,.lit 0⟩ ⟨.lit 0,[]⟩ ae dim env D M mb
    (by change 1 ≤ sf+1; omega)
    (by simpa only [RetainedFramePacket.Recipe.within,nexpr_eval,Nat.zero_add,eval_index]
      using hctl) (by omega) (by omega) hdim)
  have joint := hp.seq pk (by intro r hr; cases hr)
  simp only [mul_zero,zero_mul,zero_add,List.nil_append,Function.comp_id,mul_one] at joint
  let X := (RetainedFramePacket.Recipe.x p.ctl.1).command dim 0 env ae
  let A := ExactChannelBounds.factor X
  refine ⟨.app (.frameP [⟨p.ctl.1,.x,.q⟩]) out,width,after,
    Com.useq X P,Com.useq X S,J,K*A,L*A,B,guards,?_,?_,hg,hB⟩
  · rw [root_target]
    unfold ClosedBranchScoping.inlineCallsScoped
    have hx : ClosedBranchScoping.inlineAt targets (tf+1) (.lit 0) []
        (.frameP [⟨p.ctl.1,.x,.q⟩]) = some (.frameP [⟨p.ctl.1,.x,.q⟩],.lit 0,[]) := by
      rfl
    rw [ClosedBranchScoping.app targets (tf+1) (.lit 0) (.lit 0) width [] [] []
      _ _ _ _ hx ho]
    rfl
  · rw [root_source]
    exact joint

#verify_clean coherent
#verify_clean program

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupBoundedPackets
