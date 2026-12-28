import FormalRV.QParamSpecPPM.Production.ProductionCompile
import FormalRV.QParamSpecPPM.Production.ProductionDraftStructure
import FormalRV.QParamSpecPPM.ScopedPackets.SourceRunGrouping
import FormalRV.QParamSpecPPM.ScopedPackets.TargetSequenceCut

/-!
# Conservative obligation generator for the structural producer

This module is a conservative obligation generator for the structural producer. `buildDraft` reads the
actual pending compiler and scoper at every closed region; a checked source reassociation
(`associateDraft`) groups `coherent` runs across mixed sequence boundaries, preserving non-sequence
nodes, and whole coherent runs are selected before structural dispatch. The actual parent allocator
comparison stays mandatory. `build` returns a `Generated` record, and successful construction alone is
not a certificate: its generated conditions must be proved (`Generated.checked`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM.ProductionCompile
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

structure Generated (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr) (src : Circ) where
  stage : ProductionCompile.At ctx site src
  draft : Draft ctx sf st (.lit 0) src
  output_eq : draft.out = stage.out
  next_eq : draft.next = stage.next

def finish {ctx : Context} {sf : Nat} {st : Cursor} {site : GExpr} {src : Circ}
    (stage : ProductionCompile.At ctx site src) (d : Draft ctx sf st (.lit 0) src) :
    Option (Generated ctx sf st site src) :=
  let normalized := if AllocatedNormalization.runFragment d.out then normalize d else d
  match hd : adapt stage.out stage.next normalized with
  | none => none
  | some result => some ⟨stage, result, (adapt_out hd).1, (adapt_out hd).2⟩

/-- This only selects a local rule. The generated run checker still proves operand bounds
and distinctness, and the actual compiler/allocator comparison still checks the output. -/
def coherent : Circ → Bool
  | .seq a b => coherent a && coherent b
  | c => (Circ.runRots c).isSome

def associateDraft {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ} {off : GExpr}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st off src) :
    Option (Draft ctx sf st off src) :=
  match AllocatedAssociation.relate d.out out with
  | some shape => some (targetAssociation d out next shape)
  | none => adapt out next d

theorem associateDraft_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ} {off : GExpr}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st off src}
    (h : associateDraft out next d = some result) : result.out = out ∧ result.next = next := by
  unfold associateDraft at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · exact adapt_out h

/-- Select the original or renderer-normalized run shape before comparing allocation.
The selected comparison remains a generated condition, including all record bindings. -/
def finishDraft {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ} {off : GExpr}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st off src) :
    Option (Draft ctx sf st off src) :=
  if d.out = out then some { d with next := next }
  else
    match AllocatedAssociation.relate d.out out with
    | some shape => some (targetAssociation d out next shape)
    | none => associateDraft out next
        (if AllocatedNormalization.runFragment d.out then normalize d else d)

/-- The actual enclosing target guides call and loop bodies. This avoids imposing equality
with an independently closed and differently associated intermediate compilation. Every leaf
still proves an allocator comparison with its shared lowering rule. -/
noncomputable def buildDraft (ctx : Context) : (sf : Nat) → (st : Cursor) → (off : GExpr) →
    (site : GExpr) → (src : Circ) → Option (QParamPPMAST × GExpr) → Option (Draft ctx sf st off src)
  | 0, _, _, _, _, _ => none
  | sf+1, st, off, site, src, preferred =>
    (compileAt ctx site src).bind fun stage ↦
    let (out, next) := preferred.getD (stage.out, stage.next)
    match src with
    | .skip => finishDraft out next (skip ctx sf st off site)
    | .measure q r =>
      if (AllocatedAssociation.normalize out).out == SingleZMeasurement.target q r then
        finishDraft out next (printedMeasure ctx sf st off site q r)
      else finishDraft out next (measure ctx sf st off site q r)
    | .Rz q k =>
      if out == .nop then finishDraft out next (rz ctx sf st off site q k)
      else finishDraft out next (boundedRun ctx (sf+1) st off site (.Rz q k))
    | .ctrl q (.Rz t k) =>
      if (AllocatedAssociation.normalize out).out == .nop then
        match sf with
        | 0 => none
        | fuel + 1 => finishDraft out next (controlledRz ctx fuel st off site q t k)
      else finishDraft out next (boundedRun ctx (sf+1) st off site (.ctrl q (.Rz t k)))
    | src =>
      if coherent src then finishDraft out next (boundedRun ctx (sf+1) st off site src)
      else match src with
      | .cif record body => do
        let r ← RetainedFramePacket.recognize (.cif record body)
        finishDraft out next (r.property ▸ retainedFrame ctx (sf+1) st off site r.val)
      | .seq a b => do
        let grouped := SourceRunGrouping.normalize (.seq a b)
        if grouped.out == .seq a b then do
          let leftStage ← compileAt ctx site a
          let (left, right) ← TargetSequenceCut.cut
            (TargetSequenceCut.count leftStage.out) out
          let x ← buildDraft ctx sf st off site a (some (left, leftStage.next))
          let rightStage ← compileAt ctx x.next b
          let y ← buildDraft ctx sf x.after off x.next b (some (right, rightStage.next))
          finishDraft out next (seq x y)
        else do
          let child ← buildDraft ctx sf st off site grouped.out (some (out, next))
          finishDraft out next (reassociate grouped.shape child)
      | .ite guard a b => do
        match out with
        | .ite actualGuard ta tb =>
          if actualGuard == guard then do
            let leftStage ← compileAt ctx site a
            let x ← buildDraft ctx sf st off site a (some (ta, leftStage.next))
            let rightStage ← compileAt ctx x.next b
            let y ← buildDraft ctx sf ⟨x.after.base, st.cmap⟩ off x.next b
              (some (tb, rightStage.next))
            finishDraft out next (ite guard x y)
          else none
        | _ => none
      | .forRange v lo hi body => do
        match out with
        | .forRange w lower upper bodyOut =>
          if w == v && lower == lo && upper == hi then do
            let count ← compileAt ctx (.lit 0) body
            let pitch ← loopFootprint v hi count.next
            let inside := loopInside st v lo hi bodyOut
            let bodySite := ScopedCalls.addIndex site
              (ScopedCalls.mulIndex (loopOrdinal v lo) pitch)
            let childStage ← compileAt ctx bodySite body
            let child ← buildDraft ctx sf inside off bodySite body
              (some (bodyOut, childStage.next))
            let (bodyCirc, _, _) ←
              allocCircAt ctx.ab ctx.mb ctx.ma off inside.base inside.cmap bodyOut
            finishDraft out next (forRange v lo hi bodyOut next bodyCirc child)
          else none
        | _ => none
      | .forRangeH v lo hi body => do
        match out with
        | .forRangeH w lower upper bodyOut =>
          if w == v && lower == lo && upper == hi then do
            let count ← compileAt ctx (.lit 0) body
            let pitch ← loopFootprint v hi count.next
            let inside := loopInside st v lo hi bodyOut
            let bodySite := ScopedCalls.addIndex site
              (ScopedCalls.mulIndex (loopOrdinal v lo) pitch)
            let childStage ← compileAt ctx bodySite body
            let child ← buildDraft ctx sf inside off bodySite body
              (some (bodyOut, childStage.next))
            let (bodyCirc, _, _) ←
              allocCircAt ctx.ab ctx.mb ctx.ma off inside.base inside.cmap bodyOut
            finishDraft out next (forRangeH v lo hi bodyOut next bodyCirc child)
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
              let child ← buildDraft ctx sf st off site (sourceBody g args) (some (out, next))
              let d := call name args g pg hg hp child
              finishDraft out next (by simpa only [hm] using! d)
        else none
      -- The embed arm. The child is drafted at `off + shift`; everything else is inherited.
      -- This is the node that blocks whole-program Shor through the production route.
      | .embed shift body => do
        match out with
        | .embed shiftOut bodyOut =>
          if shiftOut == shift then do
            let childStage ← compileAt ctx site body
            let child ← buildDraft ctx sf st (.add off shift) site body
              (some (bodyOut, childStage.next))
            finishDraft out next (embed shift child)
          else none
        | _ => none
      | _ => none

theorem finishDraft_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ} {off : GExpr}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st off src}
    (h : finishDraft out next d = some result) : result.out = out ∧ result.next = next := by
  unfold finishDraft at h
  split at h
  · rename_i same
    cases h
    exact ⟨same, rfl⟩
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · exact associateDraft_out h

/-- Recursion fuel bounds syntax depth and call expansion; loop parameters remain symbolic.
Unsupported source forms and failed syntax passes return `none`. No semantic oracle is used. -/
noncomputable def build (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr) (src : Circ) :
    Option (Generated ctx sf st site src) := do
  let stage ← compileAt ctx site src
  let draft ← buildDraft ctx sf st (.lit 0) site src (some (stage.out, stage.next))
  match hd : adapt stage.out stage.next draft with
  | none => none
  | some result => some ⟨stage, result, (adapt_out hd).1, (adapt_out hd).2⟩

theorem Generated.checked {ctx : Context} {sf : Nat} {st : Cursor} {site : GExpr} {src : Circ}
    (g : Generated ctx sf st site src) (env : VarEnv) (h : g.draft.conditions env) :
    ScopedPacketProducer.Checked ctx.gs ctx.compilerGs ctx.cfg ctx.ae ctx.dim ctx.D sf
      env st g.draft.after 0 ctx.M (g.draft.lo env) (g.draft.hi env)
      src g.stage.out (g.draft.bounds env) := by
  simpa only [g.output_eq] using! g.draft.checked env h

#verify_clean finish
#verify_clean associateDraft
#verify_clean associateDraft_out
#verify_clean finishDraft
#verify_clean buildDraft
#verify_clean finishDraft_out
#verify_clean build
#verify_clean Generated.checked

end FormalRV.QParamSpecPPM.ProductionFrontend
