import FormalRV.QParamSpecPPM.CitedPacketStructure

/-! Packet structure preserves the existing drafts, including every admission and error bound. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM CitedCallSemantics
open ContextualAllocation

theorem embed_ofDraft {ctx : ProductionDraft.Context} {sf tf : Nat}
    {s0 : Scope} {r0 : Cursor} {off : GExpr} {src : Circ} {target : QParamPPMAST} (shift : GExpr)
    (d : CitedCallDraft.Draft ctx sf tf s0 r0 (.add off shift) src
      (target.substEWithAvoid (shift.freeVars []) [])) :
    embed shift (ofDraft d) = ofDraft (CitedCallDraft.embed shift d) := rfl

theorem forRange_ofDraft {ctx : ProductionDraft.Context} {sf tf : Nat}
    {s0 : Scope} {r0 : Cursor} {off : GExpr} {src : Circ} {body : QParamPPMAST}
    {v : String} {lo hi : GExpr}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : CitedCallDraft.Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    forRange layout (ofDraft d) ancillas records start pitch =
      ofDraft (CitedCallDraft.forRange layout d ancillas records start pitch) := rfl

theorem forRangeH_ofDraft {ctx : ProductionDraft.Context} {sf tf : Nat}
    {s0 : Scope} {r0 : Cursor} {off : GExpr} {src : Circ} {body : QParamPPMAST}
    {v : String} {lo hi : GExpr}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : CitedCallDraft.Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    forRangeH layout (ofDraft d) ancillas records start pitch =
      ofDraft (CitedCallDraft.forRangeH layout d ancillas records start pitch) := rfl

#verify_clean embed_ofDraft
#verify_clean forRange_ofDraft
#verify_clean forRangeH_ofDraft

end FormalRV.QParamSpecPPM.CitedPacketDraft
