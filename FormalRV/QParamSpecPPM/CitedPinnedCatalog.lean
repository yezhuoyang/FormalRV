import FormalRV.QParamSpecPPM.CitedBodyCatalog
import FormalRV.QParamSpecPPM.CitedPacketEntryTransport

/-! Catalog selection through explicit entry and body equalities, without unfolding a callee. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPinnedCatalog

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM CitedCallSemantics
open CitedPacketDraft

theorem supplied {ctx} (e : CitedBodyCatalog.Entry ctx) (wanted : CitedBodyCatalog.Key)
    (h : e.key = wanted) :
    CitedBodyCatalog.lookup ctx wanted [e] =
      some (CitedBodyCatalog.rekey h e.certificate) := by
  rw [CitedBodyCatalog.lookup, dif_pos h]

def entry {ctx sf tf off src target childScope childRecords}
    {s0 : Scope} {r0 : ContextualAllocation.Cursor}
    (d : Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0) :
    CitedBodyCatalog.Entry ctx :=
  ⟨⟨sf, tf, s0.next, r0.base, r0.cmap, off, src, target⟩, atEntry d scope records⟩

theorem cite {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedPacketFrontend.cite ctx
      (CitedBodyCatalog.catalog ctx [entry (s0 := s0) d scope records])
      sf tf s0 r0 off name args =
        some (callWithEntryBodies sourceLookup targetLookup d scope records sourceBody
          targetBody) := by
  subst childScope
  subst childRecords
  subst src
  subst target
  have hd : CitedBodyCatalog.catalog ctx [entry (s0 := s0) d rfl rfl]
      sf tf s0 r0 off g pg args =
      some d := by
    change CitedBodyCatalog.lookup ctx (CitedBodyCatalog.request sf tf s0 r0 off g pg args)
      [entry (s0 := s0) d rfl rfl] = some d
    exact (CitedBodyCatalog.lookup_singleton (entry (s0 := s0) d rfl rfl)).trans (by rfl)
  rw [CitedPacketFrontend.cite_of_body sourceLookup targetLookup d hd]
  rfl

theorem build {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CitedPacketFrontend.build ctx
      (CitedBodyCatalog.catalog ctx [entry (s0 := s0) d scope records])
      (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) =
        some (callWithEntryBodies sourceLookup targetLookup d scope records sourceBody
          targetBody) := by
  rw [CitedPacketFrontend.build_call]
  exact cite sourceLookup targetLookup d scope records sourceBody targetBody

#verify_clean entry
#verify_clean supplied
#verify_clean cite
#verify_clean build

end FormalRV.QParamSpecPPM.CitedPinnedCatalog
