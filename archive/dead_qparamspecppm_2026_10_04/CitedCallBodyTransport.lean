import FormalRV.QParamSpecPPM.CitedBackwardDraft
import FormalRV.QParamSpecPPM.CitedCallDraft

/-! Explicit source/target body equalities at retained-call boundaries.
Large caller instantiations can be checked in the kernel before applying the existing call rule. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics

def CitedCallDraft.callWithBodies {ctx sf tf s0 r0 off name g pg args src target}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedCallDraft.Draft ctx sf tf ⟨s0.next, []⟩ r0 off src target)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedCallDraft.Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) := by
  subst src
  subst target
  exact CitedCallDraft.call sourceLookup targetLookup d

def CitedBackwardDraft.callWithBodies {ctx sf tf s0 r0 off name g pg args src target}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedBackwardDraft.Draft ctx sf tf ⟨s0.next, []⟩ r0 off src target)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedBackwardDraft.Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) := by
  subst src
  subst target
  exact CitedBackwardDraft.call sourceLookup targetLookup d

#verify_clean CitedCallDraft.callWithBodies
#verify_clean CitedBackwardDraft.callWithBodies

def CitedCallDraft.callWithEntryBodies
    {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedCallDraft.Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedCallDraft.Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) := by
  subst childScope
  subst childRecords
  exact CitedCallDraft.callWithBodies sourceLookup targetLookup d sourceBody targetBody

def CitedBackwardDraft.callWithEntryBodies
    {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedBackwardDraft.Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedBackwardDraft.Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) := by
  subst childScope
  subst childRecords
  exact CitedBackwardDraft.callWithBodies sourceLookup targetLookup d sourceBody targetBody

#verify_clean CitedCallDraft.callWithEntryBodies
#verify_clean CitedBackwardDraft.callWithEntryBodies

end FormalRV.QParamSpecPPM
