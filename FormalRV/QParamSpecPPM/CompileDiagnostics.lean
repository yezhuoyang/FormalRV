import FormalRV.QParamSpecPPM.ProductionCompile

/-! **Why did `compileAt` refuse?**

`ProductionCompile.compileAt` is three passes and returns `Option`. When it returns `none` the
caller learns nothing, and the frontend above it returns `none` too, so a mis-assembled `Context`
looks exactly like an unsupported program.

Both ways I got this wrong on `Shor.prog` were silent:

* the target gadget environment had not been run through `Synthesis.resolveGadgets`, so the
  scoper met synthesis requests it refuses — and the refusal surfaces only *inside* a callee, so
  a census of the program shows nothing;
* `Context.tf` was `64`, which every example in this lane uses and which is not enough for a
  deeper call tree.

Neither is a property of the program. Both are properties of the context handed to it. This
module turns each into a sentence.

⚠ Diagnostics only. Nothing here is used by a proof, and a green diagnosis is not a certificate:
`accepted` means the three passes returned `some`, nothing more. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CompileDiagnostics

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ProductionDraft

/-- Does a target carry an unresolved synthesis request? `ScopedCalls.inlineAt` refuses
`ppmRot`, so an environment that never saw the policy makes the scoper fail for a reason that has
nothing to do with the program. -/
def hasRequest : QParamPPMAST → Bool
  | .ppmRot .. => true
  | .cond _ b | .embed _ b | .forRangeDown _ _ b => hasRequest b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => hasRequest b
  | .app a b | .ite _ a b => hasRequest a || hasRequest b
  | _ => false

/-- The predicate the diagnosis is about. Everything below defers to this rather than
re-implementing the three passes, so the message cannot drift from the behaviour. -/
def accepts (ctx : Context) (site : GExpr) (src : Circ) : Bool :=
  (ProductionCompile.compileAt ctx site src).isSome

/-- Which pass refused, and which of the two context mistakes it was. Only called when
`accepts` is already known false. -/
def explain (ctx : Context) (site : GExpr) (src : Circ) : String :=
  match Circ.toPPMPending .empty src with
  | none =>
      "stage 1 (Circ.toPPMPending) refused: the source carries a node the pending compiler " ++
      "cannot emit"
  | some (emitted, pend) =>
    match Synthesis.resolve ctx.policy (emitted.appS pend.flush) with
    | none =>
        "stage 2 (Synthesis.resolve) refused: the policy declined a synthesis request in the " ++
        "program"
    | some resolved =>
      if ctx.pgs.any (fun g ↦ hasRequest g.body) then
        "stage 3 (ScopedCalls.inlineAt) refused, and the TARGET GADGET ENVIRONMENT still " ++
        "carries synthesis requests. Run `Synthesis.resolveGadgets` on `Context.pgs` under the " ++
        "same policy as the program. ⚠ The refusal surfaces inside a callee, so the program's " ++
        "own nodes look fine."
      else if (ScopedCalls.inlineAt ctx.pgs (ctx.tf * 8) site [] resolved).isSome then
        "stage 3 (ScopedCalls.inlineAt) refused at Context.tf = " ++ toString ctx.tf ++
        " but succeeds at " ++ toString (ctx.tf * 8) ++ ". Raise `Context.tf`: this program's " ++
        "call tree is deeper than the examples this field was set for."
      else
        "stage 3 (ScopedCalls.inlineAt) refused structurally: an unknown callee, an argument " ++
        "count, a placement that is not the index map, a loop footprint, or a loop layout."

/-- `none` when the three passes accepted, otherwise the reason. -/
def diagnose? (ctx : Context) (site : GExpr) (src : Circ) : Option String :=
  if accepts ctx site src then none else some (explain ctx site src)

/-- The message a reader sees. -/
def diagnose (ctx : Context) (site : GExpr) (src : Circ) : String :=
  (diagnose? ctx site src).getD "accepted"

/-- ⚠ **THE CONTRACT.** The diagnosis is silent exactly when `compileAt` succeeds. A diagnostic
that can disagree with the thing it diagnoses is worse than none, so this is stated rather than
assumed — and it holds by construction, which is the point of deferring to `accepts`. -/
theorem diagnose_silent_iff (ctx : Context) (site : GExpr) (src : Circ) :
    (diagnose? ctx site src).isNone = accepts ctx site src := by
  unfold diagnose?
  cases h : accepts ctx site src <;> simp [h]

#verify_clean diagnose_silent_iff

end FormalRV.QParamSpecPPM.CompileDiagnostics
