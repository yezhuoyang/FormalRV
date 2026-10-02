import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSupport
import FormalRV.QParamSpecPPM.ScopedStructuralCall

/-! Reusable source-call boundary facts for the independently parsed recursive Lookup
gadget. Actual closed arithmetic expressions are evaluated in the caller; no literal-only
replacement program or assumed target semantics is used. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceCallFacts

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ClosedQromData ContextualAllocation

def value (x : Index) : Nat := x.1.eval [] []

@[simp] theorem eval_index (x : Index) (env : VarEnv) (ae : ArrEnv) :
    x.1.eval env ae = value x := closedE_eval x.1 x.2 env ae

def supportParameters (p : Parameters) : QromSourceSupport.Parameters :=
  ⟨value p.width, value p.addr, value p.anc, value p.pos, value p.stride,
    value p.segLen, value p.segStride, value p.ctl, value p.tableBase,
    value p.tableOff, value p.cb⟩

theorem evaluated_args (p : Parameters) (env : VarEnv) (ae : ArrEnv) :
    p.args.map (fun e ↦ GExpr.lit (e.eval env ae)) =
      QromSourceSupport.args (value p.depth) (supportParameters p) := by
  simp [Parameters.args, QromSourceSupport.args, supportParameters]

theorem body (p : Parameters) : ScopedCallBoundary.sourceBody lookup_source p.args =
    QromSourceSpine.body p := by qppm_kernel_rfl

theorem avoids_checked (p : Parameters) :
    SourceScopedSubstitution.avoidsCheck (lookup_source.params.zip p.args)
      lookup_source.body = true := by
  simp [SourceScopedSubstitution.avoidsCheck, Parameters.args, lookup_source]

theorem forward (gs : GadgetEnv)
    (hfound : gs.find lookup_source.name = some lookup_source) :
    SourceScopedSubstitution.forwardCalls gs lookup_source.body = true := by
  have hf : gs.find "unaryQROMSegCoh" = some lookup_source := hfound
  simp [SourceScopedSubstitution.forwardCalls, lookup_source, hf]
  exact ⟨rfl,rfl⟩

theorem depth : FormalRV.QParam.depth lookup_source.body ≤ 16 := by decide +kernel

theorem packet {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {D M lo hi : Nat} {guards : List Nat}
    {target : QParamPPMAST} {P S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ} (p : Parameters)
    (hfound : gs.find lookup_source.name = some lookup_source) (hf : 16 ≤ sf)
    (h : ScopedGuardedPacket.Packet gs sf cfg s0 s1 ae dim env 0 D M lo hi guards
      (QromSourceSpine.body p) target P S J e K L B) :
    ScopedGuardedPacket.Packet gs (sf+1) cfg s0 s1 ae dim env 0 D M lo hi guards
      (.call lookup_source.name p.args MapExpr.idM) target P S J e K L B := by
  apply ScopedStructuralCall.guarded_packet p.args hfound rfl (avoids_checked p)
    (forward gs hfound) (depth.trans hf)
  rwa [body]

#verify_clean eval_index
#verify_clean evaluated_args
#verify_clean body
#verify_clean avoids_checked
#verify_clean forward
#verify_clean depth
#verify_clean packet

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceCallFacts
