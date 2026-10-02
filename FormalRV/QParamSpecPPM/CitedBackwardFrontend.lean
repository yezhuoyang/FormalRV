import FormalRV.QParamSpecPPM.CitedBackwardLocal
import FormalRV.QParamSpecPPM.CitedBackwardDraft
import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Certificate-directed descending drafting. Body providers return the stronger backward
certificate for the exact declarations selected by lookup. Missing layouts or bodies refuse;
this frontend never invokes the transitive inliner as a fallback. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBackwardFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedBackwardDraft
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

private instance : DecidableEq Scope := fun a b ↦
  decidable_of_iff (a.next = b.next ∧ a.names = b.names) (by
    cases a; cases b; simp only [Scope.mk.injEq])

private instance : DecidableEq Cursor := fun a b ↦
  decidable_of_iff (a.base = b.base ∧ a.cmap = b.cmap) (by
    cases a; cases b; simp only [Cursor.mk.injEq])

abbrev Bodies (ctx : Context) :=
  (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (g : GadgetDef) → (pg : PPMGadget) → (args : List GExpr) →
    Option (Draft ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next))

noncomputable def leaf (ctx : Context) : (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) →
    (off : GExpr) → (src : Circ) → (target : QParamPPMAST) →
    Option (Draft ctx sf tf s0 r0 off src target)
  | sf + 1, tf + 1, s0, r0, off, .Rz q k, .nop => some (rz ctx sf tf s0 r0 off q k)
  | _, _, _, _, _, _, _ => none

noncomputable def localDraft (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (Draft ctx sf tf s0 r0 off src target) :=
  match leaf ctx sf tf s0 r0 off src target with
  | some d => some d
  | none => CitedBackwardLocal.build ctx sf tf s0 r0 off src target

noncomputable def localBodies (ctx : Context) : Bodies ctx := fun sf tf s0 r0 off g pg args ↦
  localDraft ctx sf tf ⟨s0.next, []⟩ r0 off
    (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)

abbrev Layouts (ctx : Context) := (tf : Nat) → (s0 : Scope) → (r0 : Cursor) →
  (off : GExpr) → (v : String) → (hi : GExpr) → (body : QParamPPMAST) →
  Option (DownLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v hi body)

structure Key where
  fuel : Nat
  ancilla : GExpr
  ancillaNames : ScopedCalls.AMap
  record : GExpr
  recordNames : ToCirc.CMap
  offset : GExpr
  binder : String
  upper : GExpr
  body : QParamPPMAST
  deriving DecidableEq

abbrev Certificate (ctx : Context) (k : Key) :=
  DownLayout ctx.pgs k.fuel (ctx.cfgAt k.offset) ⟨k.ancilla, k.ancillaNames⟩
    ⟨k.record, k.recordNames⟩ k.binder k.upper k.body

structure Entry (ctx : Context) where
  key : Key
  certificate : Certificate ctx key

def lookup (ctx : Context) (wanted : Key) : List (Entry ctx) → Option (Certificate ctx wanted)
  | [] => none
  | entry :: rest =>
    if h : entry.key = wanted then some (h ▸ entry.certificate) else lookup ctx wanted rest

def catalog (ctx : Context) (entries : List (Entry ctx)) : Layouts ctx :=
  fun tf s0 r0 off v hi body ↦
    lookup ctx ⟨tf, s0.next, s0.names, r0.base, r0.cmap, off, v, hi, body⟩ entries

noncomputable def assemble {ctx sf tf s0 r0 off src body v hi}
    (layout : DownLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body) :
    Option (Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeDown v hi src) (.forRangeDown v hi body)) :=
  if hs : d.after = layout.bodyScope then
    if hr : d.records = layout.bodyAfter then
      let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
      let pitch := fun env ↦ (ToCirc.recordPitch v hi (ToCirc.mWidth layout.out)).eval env ctx.ae
      some (forRangeDown layout d hs hr start pitch)
    else none
  else none

noncomputable def cite (ctx : Context) (bodies : Bodies ctx) (sf tf : Nat)
    (s0 : Scope) (r0 : Cursor) (off : GExpr) (name : String) (args : List GExpr) :
    Option (Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM)) :=
  match hg : ctx.gs.find name with
  | none => none
  | some g =>
    match hp : ctx.pgs.find? (fun p ↦ p.name == name) with
    | none => none
    | some pg => (bodies sf tf s0 r0 off g pg args).map (call hg hp)

noncomputable def build (ctx : Context) (bodies : Bodies ctx) (layouts : Layouts ctx) :
    (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (src : Circ) → (target : QParamPPMAST) → Option (Draft ctx sf tf s0 r0 off src target)
  | 0, _, _, _, _, _, _ | _, 0, _, _, _, _, _ => none
  | sf + 1, tf + 1, s0, r0, off, src, target =>
    match src, target with
    | .Rz q k, .nop => some (rz ctx sf tf s0 r0 off q k)
    | .call name args place, target =>
      if hm : place = MapExpr.idM then
        if ht : target = .call name args MapExpr.idM then
          (cite ctx bodies sf tf s0 r0 off name args).map (fun d ↦ hm ▸ ht ▸ d)
        else none
      else none
    | .forRangeDown v hi src, .forRangeDown w upper body =>
      if hv : w = v then
        if hh : upper = hi then do
          let layout ← layouts tf s0 r0 off v hi body
          let d ← build ctx bodies layouts sf tf layout.inside layout.recordInside off src body
          (assemble layout d).map (fun result ↦ by cases hv; cases hh; exact result)
        else none
      else none
    | localSrc, localTarget =>
      localDraft ctx (sf + 1) (tf + 1) s0 r0 off localSrc localTarget

#verify_clean localDraft
#verify_clean leaf
#verify_clean localBodies
#verify_clean lookup
#verify_clean catalog
#verify_clean assemble
#verify_clean cite
#verify_clean build

end FormalRV.QParamSpecPPM.CitedBackwardFrontend
