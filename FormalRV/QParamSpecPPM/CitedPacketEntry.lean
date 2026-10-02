import FormalRV.QParamSpecPPM.CitedPacketDraft

/-! Explicit entry and body pins for a retained packet call, with direct output summaries. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM CitedCallSemantics

def callWithEntryBodies
    {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) where
  after := ⟨d.after.next, []⟩
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := pg.params = g.params ∧ g.params.length = args.length ∧
    isRev name = false ∧ SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true ∧
    SourceScopedSubstitution.forwardCalls ctx.gs g.body = true ∧
    FormalRV.QParam.depth g.body ≤ sf ∧ d.conditions env
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    subst childScope
    subst childRecords
    subst src
    subst target
    exact (call sourceLookup targetLookup d).produced env h

#verify_clean callWithEntryBodies

end FormalRV.QParamSpecPPM.CitedPacketDraft
