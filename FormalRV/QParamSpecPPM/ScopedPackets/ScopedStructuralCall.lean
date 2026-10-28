import FormalRV.QParamSpecPPM.Source.SourceScopedSubstitution
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCallBoundary

/-!
# Structural bodies at a source call boundary

This module encapsulates an already produced structural body at its actual source call boundary
(`packet`, `guarded_packet`). Loops and resolved nested calls are permitted: executable capture and
resolution checks stand in for a binder-free restriction and preserve all child resource and error
guarantees. Target lookup and hygienic scoping use `ScopedCallBoundary.inline_id`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedStructuralCall

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedCallBoundary

theorem packet {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat}
    {name : String} {g : GadgetDef} {target : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ} (args : List GExpr)
    (hg : gs.find name = some g) (hfwd : isRev name = false)
    (ha : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
    (hc : SourceScopedSubstitution.forwardCalls gs g.body = true) (hf : depth g.body ≤ sf)
    (h : ScopedProgramComposition.Packet gs sf cfg s0 s1 ae dim env off D M lo hi
      (sourceBody g args) target Cp Cs J ε K L B) :
    ScopedProgramComposition.Packet gs (sf + 1) cfg s0 s1 ae dim env off D M lo hi
      (.call name args MapExpr.idM) target Cp Cs J ε K L B :=
  ⟨SourceScopedSubstitution.call_id args hg hfwd ha hc hf h.source, h.allocated, h.region⟩

theorem guarded_packet {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat} {guards : List Nat}
    {name : String} {g : GadgetDef} {target : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ} (args : List GExpr)
    (hg : gs.find name = some g) (hfwd : isRev name = false)
    (ha : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
    (hc : SourceScopedSubstitution.forwardCalls gs g.body = true) (hf : depth g.body ≤ sf)
    (h : ScopedGuardedPacket.Packet gs sf cfg s0 s1 ae dim env off D M lo hi guards
      (sourceBody g args) target Cp Cs J ε K L B) :
    ScopedGuardedPacket.Packet gs (sf + 1) cfg s0 s1 ae dim env off D M lo hi guards
      (.call name args MapExpr.idM) target Cp Cs J ε K L B :=
  ⟨SourceScopedSubstitution.call_id args hg hfwd ha hc hf h.source, h.allocated, h.region⟩

#verify_clean packet
#verify_clean guarded_packet

end FormalRV.QParamSpecPPM.ScopedStructuralCall
