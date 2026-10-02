import FormalRV.QParamSpecPPM.ProductionCompile
import FormalRV.QParamSpecPPM.ClosedBranchInterpretation

/-! The existing pending compiler and synthesis resolver with checked closed-branch scoping.
All successful stages retain equations for the actual passes and actual saved syntax. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionCompile

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

structure At (ctx : Context) (site : GExpr) (src : Circ) where
  raw : QParamPPMAST
  compilation : Circ.toQParamPPMAST src = some raw
  resolved : QParamPPMAST
  resolution : Synthesis.resolve ctx.policy raw = some resolved
  out : QParamPPMAST
  next : GExpr
  amap : ScopedCalls.AMap
  scoping : ClosedBranchScoping.inlineAt ctx.pgs ctx.tf site [] resolved =
    some (out, next, amap)

def compileAt (ctx : Context) (site : GExpr) (src : Circ) : Option (At ctx site src) :=
  match hc : Circ.toQParamPPMAST src with
  | none => none
  | some raw =>
    match hr : Synthesis.resolve ctx.policy raw with
    | none => none
    | some resolved =>
      match hs : ClosedBranchScoping.inlineAt ctx.pgs ctx.tf site [] resolved with
      | none => none
      | some (out, next, amap) => some ⟨raw, hc, resolved, hr, out, next, amap, hs⟩

structure Stage (ctx : Context) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  gadgets : PPMGadgetEnv
  resolved : QParamPPMAST
  out : QParamPPMAST
  width : GExpr
  library : Synthesis.resolveGadgets ctx.policy rawGs = some gadgets
  resolution : Synthesis.resolve ctx.policy saved = some resolved
  scoping : ClosedBranchScoping.inlineCallsScoped gadgets ctx.tf resolved = some (out, width)

def stage (ctx : Context) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (Stage ctx rawGs saved) :=
  match hg : Synthesis.resolveGadgets ctx.policy rawGs with
  | none => none
  | some gadgets =>
    match hr : Synthesis.resolve ctx.policy saved with
    | none => none
    | some resolved =>
      match ht : ClosedBranchScoping.inlineCallsScoped gadgets ctx.tf resolved with
      | none => none
      | some (out, width) => some ⟨gadgets, resolved, out, width, hg, hr, ht⟩

#verify_clean compileAt
#verify_clean stage

end FormalRV.QParamSpecPPM.ClosedProductionCompile
