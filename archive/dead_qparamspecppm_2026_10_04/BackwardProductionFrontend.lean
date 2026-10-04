import FormalRV.QParamSpecPPM.BackwardProductionBranches
import FormalRV.QParamSpecPPM.BackwardClassicalLeaves
import FormalRV.QParamSpecPPM.ClosedProductionCompile

/-! Conservative structural proof construction with preservation of earlier private records.
Every leaf is tied to actual allocated output. Exact-run dispatch checks backend admissibility
before selecting the rule; symbolic rotations may instead use the explicit approximation rule.
Unsupported syntax returns none, and successful generation still leaves scalar obligations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionFrontend

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.BackwardProductionDraft
open FormalRV.QParamSpecPPM.ClosedProductionCompile (compileAt)
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

noncomputable def buildDraft (ctx : Context) : (sf : Nat) → (st : Cursor) → (site : GExpr) →
    (src : Circ) → Option (QParamPPMAST × GExpr) → Option (Draft ctx sf st src)
  | 0, _, _, _, _ => none
  | sf+1, st, site, src, preferred =>
    do
      let (out, next) ← match preferred with
        | some selected => some selected
        | none => do
          let compiled ← compileAt ctx site src
          some (compiled.out, compiled.next)
      if ProductionFrontend.coherent src && ScopedCheckedRunIntervals.backendCheck src then
        finishDraft out next (run ctx (sf+1) st site src)
      else match src with
      | .skip => finishDraft out next (skip ctx sf st site)
      | .measure q r =>
        if (AllocatedAssociation.normalize out).out == SingleZMeasurement.target q r then
          finishDraft out next (printedMeasure ctx sf st site q r)
        else finishDraft out next (measure ctx sf st site q r)
      | .Rz q k =>
        if out == .nop then finishDraft out next (rz ctx sf st site q k) else none
      | .ite guard a b =>
        match out with
        | .ite actualGuard ta tb =>
          if actualGuard == guard then
            match hd : ClosedBranchScoping.decision guard with
            | some true => do
              let x ← buildDraft ctx sf st site a (some (ta, next))
              finishDraft out next (selectedTrue guard hd x)
            | some false => do
              let y ← buildDraft ctx sf st site b (some (tb, next))
              finishDraft out next (selectedFalse guard hd y)
            | none => do
              let leftStage ← compileAt ctx site a
              let x ← buildDraft ctx sf st site a (some (ta, leftStage.next))
              let rightStage ← compileAt ctx x.next b
              let y ← buildDraft ctx sf ⟨x.after.base, st.cmap⟩ x.next b
                (some (tb, rightStage.next))
              finishDraft out next (ite guard x y)
          else none
        | _ => none
      | .seq a b => do
        let leftStage ← compileAt ctx site a
        let (left, right) ← TargetSequenceCut.cut (TargetSequenceCut.count leftStage.out) out
        let x ← buildDraft ctx sf st site a (some (left, leftStage.next))
        let rightStage ← compileAt ctx x.next b
        let y ← buildDraft ctx sf x.after x.next b (some (right, rightStage.next))
        finishDraft out next (seq x y)
      | .cif record body =>
        match RetainedFramePacket.recognize (.cif record body) with
        | some r =>
          finishDraft out next (r.property ▸ retainedFrame ctx (sf+1) st site r.val)
        | none =>
          match out with
          | .cond _ bodyOut => do
            let child ← buildDraft ctx sf st site body (some (bodyOut, next))
            finishDraft out next (cif record child)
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
            finishDraft out next (forRange v lo hi bodyOut next bodyCirc child)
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
            finishDraft out next (forRangeH v lo hi bodyOut next bodyCirc child)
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
            let childStage ← compileAt ctx bodySite body
            let child ← buildDraft ctx sf inside bodySite body
              (some (bodyOut, childStage.next))
            let (bodyCirc, _, _) ←
              allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) inside.base inside.cmap bodyOut
            finishDraft out next (forRangeDown v hi bodyOut next bodyCirc child)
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
              finishDraft out next (by simpa only [hm] using call name args g pg hg hp child)
        else none
      | _ => none

#verify_clean buildDraft

end FormalRV.QParamSpecPPM.BackwardProductionFrontend
