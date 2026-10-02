import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupBoundedPackets
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum
import FormalRV.QParamSpecPPM.RetainedFramePacket

/-! Reuse the all-depth recursive certificate through the saved coherent wrapper and
root program. The root Pauli frame uses its existing resource-free local certificate. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerPackets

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
      (∀ r ∈ guards, value p.cb ≤ r ∧ r < value p.cb+(2^d-1)) := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg,_⟩ := LookupBoundedPackets.coherent
    sf tf dim dataEnd D M ab mb d ae env p hd hsf htf hgeo hda har hrm hdim
  exact ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg⟩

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
        r < value (rootParameters p).cb+(2^d-1)) := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg,_⟩ := LookupBoundedPackets.program
    sf tf dim dataEnd D M ab mb d ae env p hd hsf htf hgeo hda har hrm hdim
  exact ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg⟩

#verify_clean coherent
#verify_clean program

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerPackets
