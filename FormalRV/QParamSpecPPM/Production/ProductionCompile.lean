import FormalRV.QParamSpecPPM.Production.ProductionDraft

/-!
# Production compiler derivations used by the frontend

This module packages the actual compiler derivations, policy resolution and scoped outputs used by the
frontend. `compileAt` produces an `At` record (with `At.raw`), and every successful result carries
kernel-checked equations for the compiler passes (`At.compilation`, `At.pins`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionCompile

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ProductionDraft

structure At (ctx : Context) (site : GExpr) (src : Circ) where
  emitted : QParamPPMAST
  pending : PendingRun
  derivation : PendingDerivation .empty src emitted pending
  resolved : QParamPPMAST
  resolution : Synthesis.resolve ctx.policy (emitted.appS pending.flush) = some resolved
  out : QParamPPMAST
  next : GExpr
  amap : ScopedCalls.AMap
  scoping : ScopedCalls.inlineAt ctx.pgs ctx.tf site [] resolved = some (out, next, amap)

def At.raw {ctx : Context} {site : GExpr} {src : Circ} (c : At ctx site src) : QParamPPMAST :=
  c.emitted.appS c.pending.flush

def compileAt (ctx : Context) (site : GExpr) (src : Circ) : Option (At ctx site src) :=
  match hc : Circ.toPPMPending .empty src with
  | none => none
  | some (emitted, pending) =>
    match hr : Synthesis.resolve ctx.policy (emitted.appS pending.flush) with
    | none => none
    | some resolved =>
      match hs : ScopedCalls.inlineAt ctx.pgs ctx.tf site [] resolved with
      | none => none
      | some (out, next, amap) => some {
          emitted := emitted
          pending := pending
          derivation := PendingDerivation.complete src .empty emitted pending hc
          resolved := resolved
          resolution := hr
          out := out
          next := next
          amap := amap
          scoping := hs }

theorem At.compilation {ctx : Context} {site : GExpr} {src : Circ} (c : At ctx site src) :
    Circ.toQParamPPMAST src = some c.raw :=
  (toQParamPPMAST_iff_derivation src c.raw).mpr ⟨c.emitted, c.pending, c.derivation, rfl⟩

theorem At.pins {ctx : Context} {src : Circ} (c : At ctx (.lit 0) src)
    (rawGs : PPMGadgetEnv) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs) :
    ScopedProducedSpec.Pins ctx.policy rawGs ctx.pgs ctx.tf src c.raw c.resolved c.out c.next :=
  ⟨c.compilation, hl, c.resolution,
    ScopedCalls.root_derives ctx.pgs ctx.tf c.resolved c.out c.next c.amap c.scoping⟩

#verify_clean compileAt
#verify_clean At.compilation
#verify_clean At.pins

end FormalRV.QParamSpecPPM.ProductionCompile
