import FormalRV.QParamSpecPPM.BackwardProductionFrontend
import FormalRV.QParamSpecPPM.GuardedProductionLoopH
import FormalRV.QParamSpecPPM.GuardedProductionLoopDown
import FormalRV.QParamSpecPPM.GuardedBranchDraft
import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.GuardedSpecTransport

/-! Automatic guarded proof construction for actual saved targets. Ordinary successful
regions reuse the existing producer. Resource-allocating controls, sequences, ascending loops
and identity-placement calls assemble the shared guarded capsules. Failed checks remain
explicit obligations, including the actual allocator's classical map and cursor. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionDraft
open FormalRV.QParamSpecPPM.ProductionCompile (compileAt)
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- Select guarded structure before evaluating a plain draft that would fail at a retained
control. This is only a dispatch optimization; the selected draft still proves every check. -/
def needsGuarded : Circ → Bool
  | .cif r body => (RetainedFramePacket.recognize (.cif r body)).isNone
  | .forRangeDown .. => true
  | .seq a b | .ite _ a b => needsGuarded a || needsGuarded b
  | .forRange _ _ _ body | .forRangeH _ _ _ body => needsGuarded body
  | _ => false

noncomputable def buildDraft (ctx : Context) : (sf : Nat) → (st : Cursor) → (site : GExpr) →
    (src : Circ) → Option (QParamPPMAST × GExpr) → Option (Draft ctx sf st src)
  | 0, _, _, _, _ => none
  | sf+1, st, site, src, preferred =>
    match (if needsGuarded src then none else
      ProductionFrontend.buildDraft ctx (sf+1) st (.lit 0) site src preferred) with
    | some plain => some (of_plain plain)
    | none => do
      let (out, next) ← match preferred with
        | some selected => some selected
        | none => do
          let stage ← compileAt ctx site src
          some (stage.out, stage.next)
      match src with
      | .cif record body =>
        match out with
        | .cond _ bodyOut => do
          let child ← buildDraft ctx sf st site body (some (bodyOut, next))
          finish out next (cif record child)
        | _ => none
      | .seq a b => do
        let leftStage ← compileAt ctx site a
        let (left, right) ← TargetSequenceCut.cut (TargetSequenceCut.count leftStage.out) out
        let x ← buildDraft ctx sf st site a (some (left, leftStage.next))
        let rightStage ← compileAt ctx x.next b
        let y ← buildDraft ctx sf x.after x.next b (some (right, rightStage.next))
        finish out next (seq x y)
      | .ite guard a b =>
        match out with
        | .ite actualGuard ta tb =>
          if actualGuard == guard then do
            let leftStage ← compileAt ctx site a
            let x ← buildDraft ctx sf st site a (some (ta, leftStage.next))
            let rightStage ← compileAt ctx x.next b
            let y ← buildDraft ctx sf ⟨x.after.base, st.cmap⟩ x.next b
              (some (tb, rightStage.next))
            finish out next (ite guard x y)
          else none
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
  compiled : ProductionCompile.At ctx (.lit 0) src
  target : ProductionSavedFrontend.Stage ctx rawGs saved
  draft : Draft ctx sf ⟨.lit 0, []⟩ src
  output_eq : draft.out = target.out
  next_eq : draft.next = target.width

noncomputable def build (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (Generated ctx sf src rawGs saved) := do
  let compiled ← compileAt ctx (.lit 0) src
  let target ← ProductionSavedFrontend.stage ctx rawGs saved
  let d ← buildDraft ctx sf ⟨.lit 0, []⟩ (.lit 0) src (some (target.out, target.width))
  match hd : finish target.out target.width d with
  | none => none
  | some result => some ⟨compiled, target, result, (finish_out hd).1, (finish_out hd).2⟩

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.execution (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ P S : BaseCom ctx.dim, ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ∃ actual : BaseCom ctx.dim,
        ScopedGuardedPacket.Packet ctx.gs sf ctx.cfg ⟨.lit 0, []⟩ g.draft.after
          ctx.ae ctx.dim env 0 ctx.D ctx.M (g.draft.lo env) (g.draft.hi env)
          (g.draft.guards env) src g.target.out P S J
          (g.draft.bounds env).error (g.draft.bounds env).targetAmp
          (g.draft.bounds env).idealAmp (g.draft.bounds env).junkAmp ∧
        ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env saved = some actual ∧ ∀ ρ, c_eval actual ρ = c_eval P ρ := by
  obtain ⟨P, S, J, pk⟩ := g.draft.produced env h
  rw [g.output_eq] at pk
  obtain ⟨actual, ha, he⟩ :=
    (ScopedInterpretation.Realizes.of_allocated g.target.resolution g.target.scoping
      pk.allocated).denote g.target.library
  exact ⟨P, S, J, actual, pk, ha, he⟩

theorem Generated.correct (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧ ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
        actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  refine ⟨g.compiled.compilation, S, actual, pk.source.source, ha, J, ?_⟩
  intro ρ hρ
  rw [he]
  exact pk.region.lowering ρ hρ

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem Generated.approximate_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (GuardedSpecTransport.conditions_of_lowering hi pk.region hl)⟩

#verify_clean buildDraft
#verify_clean needsGuarded
#verify_clean build
#verify_clean Generated.execution
#verify_clean Generated.correct
#verify_clean Generated.approximate_source

end FormalRV.QParamSpecPPM.GuardedProductionFrontend
