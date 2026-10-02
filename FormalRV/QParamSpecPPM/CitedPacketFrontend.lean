import FormalRV.QParamSpecPPM.CitedCallFrontend
import FormalRV.QParamSpecPPM.CitedPacketStructure
import FormalRV.QParamSpecPPM.CitedPacketBranch

/-! Certificate-directed frontend. Calls select their exact source and target declarations and
request a typed packet-backed callee draft. The default provider handles only call-free bodies.
Local fallback
also checks both syntaxes before invoking the existing frontend, so it cannot expand a call tree.
Missing certificates remain an explicit refusal. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedPacketDraft
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

open CitedCallFrontend (sourceCallFree)

/-- Local drafting is the existing production path, lifted without changing its conditions. -/
noncomputable def localDraft (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (Draft ctx sf tf s0 r0 off src target) :=
  (CitedCallFrontend.localDraft ctx sf tf s0 r0 off src target).map ofDraft

/-- A provider must return a draft of the declared, substituted callee bodies. It cannot supply
an unrelated command or a postulated parent specification. Providers may cite opaque proofs. -/
abbrev Bodies (ctx : Context) :=
  (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (g : GadgetDef) → (pg : PPMGadget) → (args : List GExpr) →
    Option (Draft ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next))

noncomputable def localBodies (ctx : Context) : Bodies ctx := fun sf tf s0 r0 off g pg args ↦
  localDraft ctx sf tf ⟨s0.next, []⟩ r0 off
    (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)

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

theorem cite_of_body {ctx : Context} {bodies : Bodies ctx} {sf tf s0 r0 off name g pg args}
    (hg : ctx.gs.find name = some g)
    (hp : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next))
    (hd : bodies sf tf s0 r0 off g pg args = some d) :
    cite ctx bodies sf tf s0 r0 off name args = some (call hg hp d) := by
  unfold cite
  split
  · rename_i h
    simp only [h, reduceCtorEq] at hg
  · rename_i g' h
    have he : g' = g := Option.some.inj (h.symm.trans hg)
    subst g'
    split
    · rename_i h
      simp only [h, reduceCtorEq] at hp
    · rename_i pg' h
      have he : pg' = pg := Option.some.inj (h.symm.trans hp)
      subst pg'
      rw [hd]
      rfl

noncomputable def buildWithLayouts (ctx : Context) (bodies : Bodies ctx)
    (layouts : CitedLoopDraft.Layouts ctx) :
    (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (src : Circ) → (target : QParamPPMAST) → Option (Draft ctx sf tf s0 r0 off src target)
  | 0, _, _, _, _, _, _ | _, 0, _, _, _, _, _ => none
  | sf + 1, tf + 1, s0, r0, off, src, target =>
    if sourceCallFree src && callFree target then
      localDraft ctx (sf + 1) (tf + 1) s0 r0 off src target
    else match src, target with
    | .call name args place, target =>
      if hm : place = MapExpr.idM then
        if ht : target = .call name args MapExpr.idM then
          (cite ctx bodies sf tf s0 r0 off name args).map (fun d ↦ hm ▸ ht ▸ d)
        else none
      else none
    | .seq a b, .app ta tb => do
      let x ← buildWithLayouts ctx bodies layouts sf tf s0 r0 off a ta
      let y ← buildWithLayouts ctx bodies layouts sf tf x.after x.records off b tb
      return seq x y
    | .embed shift body, .embed actual target =>
      if he : actual = shift then
        (buildWithLayouts ctx bodies layouts sf tf s0 r0 (.add off shift) body
          (target.substEWithAvoid (shift.freeVars []) [])).map
            (fun d ↦ by cases he; exact embed shift d)
      else none
    | .ite guard a b, .ite actual ta tb =>
      if he : actual = guard then do
        let x ← buildWithLayouts ctx bodies layouts sf tf s0 r0 off a ta
        let y ← buildWithLayouts ctx bodies layouts sf tf ⟨x.after.next, s0.names⟩
          ⟨x.records.base, r0.cmap⟩ off b tb
        return (by cases he; exact CitedPacketDraft.ite guard x y)
      else none
    | .forRange v lo hi src, .forRange w lower upper body =>
      if hv : w = v then
        if hl : lower = lo then
          if hh : upper = hi then do
            let layout ← layouts tf s0 r0 off v lo hi body
            let d ← buildWithLayouts ctx bodies layouts sf tf
              layout.inside layout.recordInside off src body
            (CitedPacketDraft.assemble false layout d).map
              (fun result ↦ by cases hv; cases hl; cases hh; exact result)
          else none
        else none
      else none
    | .forRangeH v lo hi src, .forRangeH w lower upper body =>
      if hv : w = v then
        if hl : lower = lo then
          if hh : upper = hi then do
            let layout ← layouts tf s0 r0 off v lo hi body
            let d ← buildWithLayouts ctx bodies layouts sf tf
              layout.inside layout.recordInside off src body
            (CitedPacketDraft.assemble true layout d).map
              (fun result ↦ by cases hv; cases hl; cases hh; exact result)
          else none
        else none
      else none
    | _, _ => none

/-- Structural dispatch never falls back to the old inlining path for a source or target call.
Sequence association is checked literally here; other associations need a proved adapter. -/
noncomputable def build (ctx : Context) (bodies : Bodies ctx) :
    (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (src : Circ) → (target : QParamPPMAST) → Option (Draft ctx sf tf s0 r0 off src target) :=
  buildWithLayouts ctx bodies (CitedLoopDraft.none ctx)

theorem build_call (ctx : Context) (bodies : Bodies ctx) (sf tf : Nat)
    (s0 : Scope) (r0 : Cursor) (off : GExpr) (name : String) (args : List GExpr) :
    build ctx bodies (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) =
        cite ctx bodies sf tf s0 r0 off name args := by
  simp [build, buildWithLayouts, sourceCallFree]

theorem local_source_call_refused (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (name : String) (args : List GExpr) (place : MapExpr) (target : QParamPPMAST) :
    localDraft ctx sf tf s0 r0 off (.call name args place) target = none := by
  simp only [localDraft, CitedCallFrontend.local_source_call_refused, Option.map_none]

theorem local_target_call_refused (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (name : String) (args : List GExpr) (place : MapExpr) :
    localDraft ctx sf tf s0 r0 off src (.call name args place) = none := by
  simp only [localDraft, CitedCallFrontend.local_target_call_refused, Option.map_none]

#verify_clean localDraft
#verify_clean cite
#verify_clean cite_of_body
#verify_clean build
#verify_clean build_call
#verify_clean buildWithLayouts
#verify_clean local_source_call_refused
#verify_clean local_target_call_refused

end FormalRV.QParamSpecPPM.CitedPacketFrontend
