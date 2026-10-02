import FormalRV.QParamSpecPPM.PendingCompiler
import FormalRV.QParamPPM.Synthesis

/-! The production pending compiler and synthesis pass, preserving target calls. Scoping
and semantic admission are supplied later by `CitedCallProducer`; successful compilation
alone is not a certificate. No inlining, layout or quantum assumption occurs in this stage. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCompile

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

structure At (policy : Synthesis.Policy) (src : Circ) where
  emitted : QParamPPMAST
  pending : PendingRun
  derivation : PendingDerivation .empty src emitted pending
  resolved : QParamPPMAST
  resolution : Synthesis.resolve policy (emitted.appS pending.flush) = some resolved

def At.raw {policy src} (c : At policy src) : QParamPPMAST :=
  c.emitted.appS c.pending.flush

def compile (policy : Synthesis.Policy) (src : Circ) : Option (At policy src) :=
  match hc : Circ.toPPMPending .empty src with
  | none => none
  | some (emitted, pending) =>
    match hr : Synthesis.resolve policy (emitted.appS pending.flush) with
    | none => none
    | some resolved => some {
        emitted := emitted
        pending := pending
        derivation := PendingDerivation.complete src .empty emitted pending hc
        resolved := resolved
        resolution := hr }

theorem At.compilation {policy src} (c : At policy src) :
    Circ.toQParamPPMAST src = some c.raw :=
  (toQParamPPMAST_iff_derivation src c.raw).mpr ⟨c.emitted, c.pending, c.derivation, rfl⟩

theorem compile_call (policy : Synthesis.Policy) (name : String) (args : List GExpr)
    (place : MapExpr) :
    (compile policy (.call name args place)).map At.resolved =
      some (.call name args place) := rfl

#verify_clean At.compilation
#verify_clean compile_call

end FormalRV.QParamSpecPPM.CitedCompile
