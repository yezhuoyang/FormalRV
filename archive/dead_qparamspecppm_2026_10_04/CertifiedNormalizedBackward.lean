import FormalRV.QParamSpecPPM.CertifiedNormalizedRun
import FormalRV.QParamSpecPPM.CertifiedBackwardLoop

/-! The printed descending-loop route preserves past private records as well as unit bounds.
Its body and record pitch are derived from the normalized syntax at the actual caller entry. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedNormalizedBackward

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics ScopedCalls ToCirc
open ProductionDraft (Context)
open ScopedRunIntervals (ancStart recordStart)
open ScopedCheckedRun (merged)
open ScopedRunAllocation (preparationCount)

noncomputable def draft (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (fragment : AllocatedNormalization.runFragment (ScopedCheckedRun.target site src) = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some (DJTransport.normApp (ScopedCheckedRun.target site src), s1.next, s1.names)) :
    CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target where
  after := s1
  records := (ProductionDraft.run ctx sf r0 off site src).after
  lo := (ProductionDraft.run ctx sf r0 off site src).lo
  hi := (ProductionDraft.run ctx sf r0 off site src).hi
  bounds _ := ScopedProductionCore.Bounds.exact
  conditions env := (ProductionDraft.run ctx sf r0 off site src).conditions env ∧
    ancStart (ctx.cfgAt off) env ctx.ae site + preparationCount (merged src) ≤
      ctx.mb.eval env ctx.ae ∧
    ctx.mb.eval env ctx.ae ≤ recordStart (ctx.cfgAt off) r0 env ctx.ae
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨⟨hf, hc, hb, hda, _, hrm, hm, hdim⟩, har, hr⟩ := h
    obtain ⟨S, _, _, pk⟩ := PrimitiveRunBackward.packet ctx.gs sf ctx.pgs
      ((merged src).length + 16) (ctx.cfgAt off) r0 env ctx.ae ctx.dim ctx.D
      (ctx.mb.eval env ctx.ae) site (.lit 0) [] src hf le_rfl hc hb hda har hr
      (by simpa only [Context.cfgAt, hm] using hrm)
      (by simpa only [Context.cfgAt, hm] using hdim)
    refine ⟨_, S, ScopedCheckedRun.junk (ctx.cfgAt off) r0 env ctx.ae ctx.dim site src,
      pk.source, .region closed scope (AllocatedNormalization.normApp fragment pk.allocated), ?_⟩
    simpa only [ProductionDraft.run, ScopedProductionCore.Bounds.exact,
      Context.cfgAt, hm] using pk.region

noncomputable def certificate {ctx sf tf s0 r0 off src target} (site : GExpr)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 target)
    (closed : callFree target = true)
    (shape : DJTransport.normApp (ScopedCheckedRun.target site src) = s.out)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true)
    (fragment : AllocatedNormalization.runFragment (ScopedCheckedRun.target site src) = true) :
    CertifiedBackwardLocal.Certificate ctx sf tf s0 r0 off src target where
  packet := draft ctx sf tf s0 s.after r0 off site src target closed fragment
    (by rw [shape]; exact s.scope)
  out := s.out
  circ := (CertifiedNormalizedRun.allocation (ctx.cfgAt off) r0 site src backend fragment).circ
  width := s.records
  scope_eq := s.scope
  allocated := by
    simpa only [shape] using
      (CertifiedNormalizedRun.allocation (ctx.cfgAt off) r0 site src backend fragment).allocation
  width_eq := s.width

noncomputable def localRun (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (CertifiedBackwardLocal.Certificate ctx sf tf s0 r0 off src target) :=
  if hc : callFree target = true then
    match hs : inlineAt ctx.pgs tf s0.next s0.names target with
    | none => none
    | some (out, next, names) =>
      if shape : DJTransport.normApp (ScopedCheckedRun.target s0.next src) = out then
        if backend : ScopedCheckedRunIntervals.backendCheck src = true then
          if fragment :
              AllocatedNormalization.runFragment (ScopedCheckedRun.target s0.next src) =
                true then
            some (certificate s0.next
              (CitedScopeSummary.Summary.local (after := ⟨next, names⟩) hc hs)
              hc shape backend fragment)
          else none
        else none
      else none
  else none

noncomputable def build (ctx : Context) : (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) →
    (off : GExpr) → (src : Circ) → (target : QParamPPMAST) →
      Option (CertifiedBackwardLocal.Certificate ctx sf tf s0 r0 off src target)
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
                (fun c ↦ hm ▸ ht ▸ CertifiedBackwardLocal.call hg hp ha c)
            else none
      else none
    else none
  | sf, tf, s0, r0, off, src, target => localRun ctx sf tf s0 r0 off src target

noncomputable def loop (ctx : ProductionDraft.Context) :
    CertifiedFrontend.Local ctx
  | sf + 1, tf + 1, s0, r0, off, .forRangeDown v hi src, .forRangeDown w upper target =>
    if hv : w = v then
      if hh : upper = hi then do
        let c ← build ctx sf tf ⟨.lit 0, []⟩ r0 off src target
        let result ← CertifiedBackwardLocal.deriveLoop (s0 := s0) (r0 := r0) v hi
          c.forget.scopeSummary
          (fun s r ↦ build ctx sf tf s r off src target)
        return (by cases hv; cases hh; exact result.forget)
      else none
    else none
  | _, _, _, _, _, _, _ => none

#verify_clean draft
#verify_clean certificate
#verify_clean localRun
#verify_clean build
#verify_clean loop

end FormalRV.QParamSpecPPM.CertifiedNormalizedBackward
