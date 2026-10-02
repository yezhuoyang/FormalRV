import FormalRV.QParamSpecPPM.BackwardProductionFrontend
import FormalRV.QParamSpecPPM.ClosedProductionCompile
import FormalRV.QParamSpecPPM.SelectedBranchDraft
import FormalRV.QParamSpecPPM.GuardedProductionFrontend

/-! Automatic proof construction through closed parameter recursion. Existing guarded
drafts supply gates, loops, measured branches and source call boundaries. Only dispatch and
the scoping stage differ; successful construction still requires all generated conditions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionDraft
open FormalRV.QParamSpecPPM.ClosedProductionCompile
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

def needsClosed : Circ → Bool
  | .call .. => true
  | .seq a b => needsClosed a || needsClosed b
  | .ite p a b => (ClosedBranchScoping.decision p).isSome || needsClosed a || needsClosed b
  | .cif _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
      | .forRangeDown _ _ b => needsClosed b
  | _ => false

noncomputable def buildDraft (ctx : Context) : (sf : Nat) → (st : Cursor) → (site : GExpr) →
    (src : Circ) → Option (QParamPPMAST × GExpr) → Option (Draft ctx sf st src)
  | 0, _, _, _, _ => none
  | sf+1, st, site, src, preferred =>
    if !needsClosed src then
      GuardedProductionFrontend.buildDraft ctx (sf+1) st site src preferred
    else do
      let (out, next) ← match preferred with
        | some selected => some selected
        | none => do
          let compiled ← compileAt ctx site src
          some (compiled.out, compiled.next)
      match src with
      | .ite guard a b =>
        match out with
        | .ite actualGuard ta tb =>
          if actualGuard == guard then
            match hd : ClosedBranchScoping.decision guard with
            | some true => do
              let x ← buildDraft ctx sf st site a (some (ta, next))
              finish out next (selectedTrue guard hd x)
            | some false => do
              let y ← buildDraft ctx sf st site b (some (tb, next))
              finish out next (selectedFalse guard hd y)
            | none => do
              let leftStage ← compileAt ctx site a
              let x ← buildDraft ctx sf st site a (some (ta, leftStage.next))
              let rightStage ← compileAt ctx x.next b
              let y ← buildDraft ctx sf ⟨x.after.base, st.cmap⟩ x.next b
                (some (tb, rightStage.next))
              finish out next (ite guard x y)
          else none
        | _ => none
      | .seq a b => do
        let leftStage ← compileAt ctx site a
        let (left, right) ← TargetSequenceCut.cut (TargetSequenceCut.count leftStage.out) out
        let x ← buildDraft ctx sf st site a (some (left, leftStage.next))
        let rightStage ← compileAt ctx x.next b
        let y ← buildDraft ctx sf x.after x.next b (some (right, rightStage.next))
        finish out next (seq x y)
      | .cif record body =>
        match out with
        | .cond _ bodyOut => do
          let child ← buildDraft ctx sf st site body (some (bodyOut, next))
          finish out next (cif record child)
        | _ => none
      | .forRange v lo hi body =>
        match out with
        | .forRange w lower upper bodyOut =>
          if w == v && lower == lo && upper == hi then do
            let count ← compileAt ctx (.lit 0) body
            let pitch ← loopFootprint v hi count.next
            let inside := loopInside st v lo hi bodyOut
            let bodySite := ScopedCalls.addIndex site
              (ScopedCalls.mulIndex (loopOrdinal v lo) pitch)
            let childStage ← compileAt ctx bodySite body
            let child ← buildDraft ctx sf inside bodySite body (some (bodyOut, childStage.next))
            let (bodyCirc, _, _) ←
              allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) inside.base inside.cmap bodyOut
            finish out next (forRange v lo hi bodyOut next bodyCirc child)
          else none
        | _ => none
      | .forRangeH v lo hi body =>
        match out with
        | .forRangeH w lower upper bodyOut =>
          if w == v && lower == lo && upper == hi then do
            let count ← compileAt ctx (.lit 0) body
            let pitch ← loopFootprint v hi count.next
            let inside := loopInside st v lo hi bodyOut
            let bodySite := ScopedCalls.addIndex site
              (ScopedCalls.mulIndex (loopOrdinal v lo) pitch)
            let childStage ← compileAt ctx bodySite body
            let child ← buildDraft ctx sf inside bodySite body (some (bodyOut, childStage.next))
            let (bodyCirc, _, _) ←
              allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) inside.base inside.cmap bodyOut
            finish out next (forRangeH v lo hi bodyOut next bodyCirc child)
          else none
        | _ => none
      | .forRangeDown v hi body =>
        match out with
        | .forRangeDown w upper bodyOut =>
          if w == v && upper == hi then do
            let count ← compileAt ctx (.lit 0) body
            let pitch ← loopFootprint v hi count.next
            let inside := ScopedCheckedRunLoops.inside st v hi bodyOut
            let bodySite := ScopedCalls.addIndex site (ScopedCalls.mulIndex (.var v) pitch)
            match descendingRun? ctx sf st v hi bodySite body bodyOut next with
            | some d => finish out next d
            | none =>
              match (if mWidth bodyOut == .lit 0 then none else
                BackwardProductionFrontend.buildDraft ctx (sf+1) st site
                  (.forRangeDown v hi body) (some (out, next))) with
              | some d => finish out next d.toDraft
              | none => do
                let childStage ← compileAt ctx bodySite body
                let child ← buildDraft ctx sf inside bodySite body
                  (some (bodyOut, childStage.next))
                let (bodyCirc, _, _) ←
                  allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) inside.base inside.cmap bodyOut
                finish out next (forRangeDownSame v hi bodyOut next bodyCirc child)
          else none
        | _ => none
      | .call name args place =>
        if hm : place = MapExpr.idM then
          match hg : ctx.gs.find name with
          | none => none
          | some g =>
            match hp : ctx.compilerGs.find? (fun d ↦ d.name == name) with
            | none => none
            | some pg => do
              let child ← buildDraft ctx sf st site (sourceBody g args) (some (out, next))
              finish out next (by simpa only [hm] using call name args g pg hg hp child)
        else none
      | _ => none

structure Generated (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  compiled : At ctx (.lit 0) src
  target : Stage ctx rawGs saved
  draft : Draft ctx sf ⟨.lit 0, []⟩ src
  output_eq : draft.out = target.out
  next_eq : draft.next = target.width

noncomputable def build (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (Generated ctx sf src rawGs saved) := do
  let compiled ← compileAt ctx (.lit 0) src
  let target ← stage ctx rawGs saved
  let d ← buildDraft ctx sf ⟨.lit 0, []⟩ (.lit 0) src (some (target.out, target.width))
  match hd : finish target.out target.width d with
  | none => none
  | some result => some ⟨compiled, target, result, (finish_out hd).1, (finish_out hd).2⟩

#verify_clean needsClosed
#verify_clean buildDraft
#verify_clean build

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
