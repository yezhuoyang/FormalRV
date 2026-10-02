import FormalRV.QParamSpecPPM.CertifiedPacket

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation

variable {ctx : ProductionDraft.Context} {sf tf : Nat} {s0 childScope : Scope}
    {r0 childRecords : Cursor} {off : GExpr} {name : String} {g : GadgetDef}
    {pg : PPMGadget} {args : List GExpr} {src : Circ} {target : QParamPPMAST}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (arity : pg.params.length = args.length)
    (c : Certificate ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next)

theorem call_after :
    (callWithEntryBodies sourceLookup targetLookup arity c scope records
      sourceBody targetBody).packet.after = ⟨c.packet.after.next, []⟩ := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

theorem call_records :
    (callWithEntryBodies sourceLookup targetLookup arity c scope records
      sourceBody targetBody).packet.records = c.packet.records := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

theorem call_bounds :
    (callWithEntryBodies sourceLookup targetLookup arity c scope records
      sourceBody targetBody).packet.bounds = c.packet.bounds := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

#verify_clean call_after
#verify_clean call_records
#verify_clean call_bounds
end FormalRV.QParamSpecPPM.CertifiedPacket
