import FormalRV.QParamSpecPPM.CertifiedPacketRun
import FormalRV.QParamSpecPPM.CitedBackwardFrontend
import FormalRV.QParamSpecPPM.CitedDraftInterop

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedBackwardLocal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc
open ProductionDraft (Context)

structure Certificate (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) where
  packet : CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target
  out : QParamPPMAST
  circ : Circ
  width : GExpr
  scope_eq : inlineAt ctx.pgs tf s0.next s0.names target =
    some (out, packet.after.next, packet.after.names)
  allocated : allocCircAt ctx.ab ctx.mb ctx.ma off r0.base r0.cmap out =
    some (circ, packet.records.base, packet.records.cmap)
  width_eq : mWidth out = width

def Certificate.forget {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) :
    CertifiedPacket.Certificate ctx sf tf s0 r0 off src target :=
  ⟨CitedPacketDraft.ofDraft (CitedCallDraft.ofBackward c.packet),
    c.out, c.circ, c.width, c.scope_eq, c.allocated, c.width_eq⟩

noncomputable def run {ctx sf tf s0 r0 off src target} (site : GExpr)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 target)
    (closed : callFree target = true)
    (shape : ScopedCheckedRun.target site src = s.out)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true) :
    Certificate ctx sf tf s0 r0 off src target where
  packet := CitedBackwardDraft.runAt ctx sf tf s0 s.after r0 off site src target closed
    (by rw [show (ProductionDraft.run ctx sf r0 off site src).out = s.out from shape]
        exact s.scope)
  out := s.out
  circ := (CitedAllocationSummary.run (ctx.cfgAt off) r0 site src backend).circ
  width := s.records
  scope_eq := s.scope
  allocated := by
    simpa only [shape] using
      (CitedAllocationSummary.run (ctx.cfgAt off) r0 site src backend).allocation
  width_eq := s.width

noncomputable def call {ctx sf tf s0 r0 off name g pg args}
    (hg : ctx.gs.find name = some g)
    (hp : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (arity : pg.params.length = args.length)
    (c : Certificate ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) where
  packet := CitedBackwardDraft.call hg hp c.packet
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ pg _ hp arity c.scope_eq
  allocated := c.allocated
  width_eq := c.width_eq

noncomputable def localRun (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (Certificate ctx sf tf s0 r0 off src target) :=
  if hc : callFree target = true then
    match hs : inlineAt ctx.pgs tf s0.next s0.names target with
    | none => none
    | some (out, next, names) =>
      if shape : ScopedCheckedRun.target s0.next src = out then
        if backend : ScopedCheckedRunIntervals.backendCheck src = true then
          some (run s0.next
            (CitedScopeSummary.Summary.local (after := ⟨next, names⟩) hc hs) hc shape backend)
        else none
      else none
  else none

noncomputable def build (ctx : Context) : (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) →
    (off : GExpr) → (src : Circ) → (target : QParamPPMAST) →
      Option (Certificate ctx sf tf s0 r0 off src target)
  | sf + 1, tf + 1, s0, r0, off, .call name args place, target =>
    if hm : place = MapExpr.idM then
      if ht : target = .call name args MapExpr.idM then
        match hg : ctx.gs.find name with
        | none => none
        | some g =>
          match hp : ctx.pgs.find? (fun p ↦ p.name == name) with
          | none => none
          | some pg =>
            if ha : pg.params.length = args.length then
              (localRun ctx sf tf ⟨s0.next, []⟩ r0 off
                (ScopedCallBoundary.sourceBody g args)
                (ScopedCallBoundary.targetBody pg args s0.next)).map
                (fun c ↦ hm ▸ ht ▸ call hg hp ha c)
            else none
      else none
    else none
  | sf, tf, s0, r0, off, src, target => localRun ctx sf tf s0 r0 off src target

#verify_clean Certificate.forget
#verify_clean run
#verify_clean call
#verify_clean localRun
#verify_clean build
end FormalRV.QParamSpecPPM.CertifiedBackwardLocal

