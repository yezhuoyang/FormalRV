import FormalRV.QParamSpecSys.Guarded.GuardedNamedTransport

/-! Lexical rebinding preserves the exact selected opaque entry, so an existing caller
admission can be reused when a source rewrite changes only how actual arguments are computed.
The proof retains the implementation and child receipt rather than producing a new execution.
-/
namespace FormalRV.QParamSpecSys.GuardedExactRebinding
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentTrace GuardedCallInterface GuardedBoundaryAssembly
set_option autoImplicit false

theorem call {timing : SysParams} {gadgets : List SysGadget} {globals locals target : Bindings}
    {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
    {fuel offset nextOffset : Nat} {name : String} {args nextArgs : List IdxExpr}
    {time nextTime : Time}
    (original : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time)
    (closed : (nextTime.value :: nextArgs).all (exprClosed (target ++ globals)) = true)
    (same : GuardedNamedTransport.values globals target nextArgs =
      GuardedNamedTransport.values globals locals args)
    (started : SourceCompletion.start globals target nextOffset nextTime =
      SourceCompletion.start globals locals offset time)
    {trace : List Event} {protocol : Protocol.State}
    (implementation : Implementation timing (envOf globals) extra
      original.inferred.interface protocol trace)
    (returned : implementation.summary.outputs.length = original.returned)
    (children : Block timing (envOf globals) extra trace)
    (source : GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra fuel
      (SourceCompletion.arguments globals locals original.gadget args)
      (SourceCompletion.start globals locals offset time) original.gadget.body trace
      children.entries)
    (receipt : GuardedBoundaryParents.Receipt children implementation) :
    GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra (fuel + 1)
      target nextOffset (.call name nextArgs nextTime) trace [.call implementation] := by
  refine .call (GuardedNamedTransport.rebind original closed same started)
    implementation returned children ?_ receipt
  change GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra fuel
    (SourceCompletion.arguments globals target original.gadget nextArgs)
    (SourceCompletion.start globals target nextOffset nextTime) original.gadget.body
    trace children.entries
  rw [GuardedNamedTransport.arguments_same same original.gadget, started]
  exact source

#verify_clean call

/-- Rebind an existing source call derivation without changing its chosen boundary entries. -/
theorem layout {timing : SysParams} {gadgets : List SysGadget}
    {globals locals target : Bindings} {specs : ParametricCallAssembly.Specifications}
    {extra : MachineContract.Axis → SysOp → Nat} {level offset nextOffset : Nat}
    {name : String} {args nextArgs : List IdxExpr} {time nextTime : Time}
    {trace : List Event} {entries : List (Entry timing (envOf globals) extra)}
    (source : GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra level
      locals offset (.call name args time) trace entries)
    (closed : (nextTime.value :: nextArgs).all (exprClosed (target ++ globals)) = true)
    (same : GuardedNamedTransport.values globals target nextArgs =
      GuardedNamedTransport.values globals locals args)
    (started : SourceCompletion.start globals target nextOffset nextTime =
      SourceCompletion.start globals locals offset time) :
    GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra level
      target nextOffset (.call name nextArgs nextTime) trace entries := by
  cases source with
  | call named implementation returned children source receipt =>
      exact call named closed same started implementation returned children source receipt

#verify_clean layout
end FormalRV.QParamSpecSys.GuardedExactRebinding
