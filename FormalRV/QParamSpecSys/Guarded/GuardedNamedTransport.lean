import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy

/-! Reuse a named guarded contract at a different lexical call site with the same evaluated
arguments and absolute start. The complete source inventory, fixed interface, resource fields
and recursive child proofs are retained. No callee body or resource interpreter is rerun.
-/
namespace FormalRV.QParamSpecSys.GuardedNamedTransport
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
set_option autoImplicit false

variable {gadgets : List SysGadget} {globals locals target : Bindings}
  {specs : ParametricCallAssembly.Specifications} {fuel offset nextOffset : Nat}
  {name : String} {args nextArgs : List IdxExpr} {time nextTime : Time}

def values (globals locals : Bindings) (args : List IdxExpr) : List Nat :=
  args.map (fun arg ↦ arg.eval (envOf (locals ++ globals)))

theorem arguments_same
    (same : values globals target nextArgs = values globals locals args) (gadget : SysGadget) :
    SourceCompletion.arguments globals target gadget nextArgs =
      SourceCompletion.arguments globals locals gadget args :=
  congrArg (List.zip gadget.formals) same

/-- Rebinding preserves the data fields literally and transports only their proof indices.
The new source call must itself be closed; equal default evaluations do not imply closure. -/
def rebind
    (original : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time)
    (closed : (nextTime.value :: nextArgs).all (exprClosed (target ++ globals)) = true)
    (same : values globals target nextArgs = values globals locals args)
    (started : SourceCompletion.start globals target nextOffset nextTime =
      SourceCompletion.start globals locals offset time) :
    GuardedNamedInterface.Certificate gadgets globals target specs
      fuel nextOffset name nextArgs nextTime := by
  have scope := arguments_same same original.gadget
  have span : SourceCompletion.span globals target original.gadget nextArgs =
      SourceCompletion.span globals locals original.gadget args := by
    unfold SourceCompletion.span
    rw [scope]
  have arity : nextArgs.length = original.gadget.formals.length := by
    have old := original.closed
    simp only [Bool.and_eq_true, beq_iff_eq] at old
    have lengths := congrArg List.length same
    simp only [values, List.length_map] at lengths
    exact lengths.trans old.1.1
  have scalar := closed
  simp only [List.all_cons, Bool.and_eq_true] at scalar
  refine {
    gadget := original.gadget
    found := original.found
    closed := by simp only [arity, beq_self_eq_true, scalar.1, scalar.2, Bool.and_self]
    spanClosed := by simpa only [scope] using original.spanClosed
    fieldsClosed := by
      simpa only [ParametricCallAssembly.resourceClosed, scope] using original.fieldsClosed
    potential := ⟨original.potential.ops, by
      simpa only [scope, started] using original.potential.exact⟩
    budget := original.budget
    namedBudget := by
      simpa only [ParametricCallAssembly.callFields, scope] using original.namedBudget
    profile := original.profile
    namedProfile := by
      simpa only [ParametricCallAssembly.callFields, scope] using original.namedProfile
    returned := original.returned
    namedReturn := by
      simpa only [ParametricCallAssembly.callFields, scope] using original.namedReturn
    duration := by simpa only [span] using original.duration
    inferred := {
      interface := original.inferred.interface
      window := by simpa only [started, span] using original.inferred.window
      inputs := original.inferred.inputs
      privateOrigins := original.inferred.privateOrigins
      budget := original.inferred.budget
      valid := original.inferred.valid
      boundary := original.inferred.boundary } }

variable
  (original : GuardedNamedInterface.Certificate gadgets globals locals specs
    fuel offset name args time)
  (closed : (nextTime.value :: nextArgs).all (exprClosed (target ++ globals)) = true)
  (same : values globals target nextArgs = values globals locals args)
  (started : SourceCompletion.start globals target nextOffset nextTime =
    SourceCompletion.start globals locals offset time)

theorem interface_preserved :
    (rebind original closed same started).inferred.interface = original.inferred.interface := rfl

theorem fields_preserved :
    (rebind original closed same started).budget = original.budget ∧
    (rebind original closed same started).profile = original.profile ∧
    (rebind original closed same started).returned = original.returned ∧
    (rebind original closed same started).potential.ops = original.potential.ops :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem language_preserved :
    (rebind original closed same started).allowed = original.allowed := by
  change SystemExecutionPaths.language gadgets globals fuel
    (envOf (SourceCompletion.arguments globals target original.gadget nextArgs ++ globals))
    (SourceCompletion.start globals target nextOffset nextTime) original.gadget.body = _
  rw [arguments_same same original.gadget, started]
  rfl

/-- The local family includes every descendant receipt, not merely a flat physical body. -/
abbrev Family {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    (original : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time) : Prop :=
  ∀ trace, original.allowed trace → ∃ protocol,
    ∃ implementation : Implementation timing (envOf globals) extra
        original.inferred.interface protocol trace,
      implementation.summary.outputs.length = original.returned ∧
      ∃ children : GuardedBoundaryAssembly.Block timing (envOf globals) extra trace,
        GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra fuel
          (SourceCompletion.arguments globals locals original.gadget args)
          (SourceCompletion.start globals locals offset time) original.gadget.body
          trace children.entries ∧
        Nonempty (GuardedBoundaryParents.Receipt children implementation)

theorem family_preserved {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    (family : Family (timing := timing) (extra := extra) original) :
    Family (timing := timing) (extra := extra) (rebind original closed same started) := by
  intro trace allowed
  rw [language_preserved original closed same started] at allowed
  obtain ⟨protocol, implementation, returned, children, source, receipt⟩ := family trace allowed
  refine ⟨protocol, implementation, returned, children, ?_, receipt⟩
  change GuardedBoundaryHierarchy.Layout timing gadgets globals specs extra fuel
    (SourceCompletion.arguments globals target original.gadget nextArgs)
    (SourceCompletion.start globals target nextOffset nextTime) original.gadget.body
    trace children.entries
  rw [arguments_same same original.gadget, started]
  exact source

include closed same started in
theorem caller_contract {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    (family : Family (timing := timing) (extra := extra) original) :
    GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
      target nextOffset (.call name nextArgs nextTime) :=
  GuardedBoundaryHierarchy.call_contract (rebind original closed same started)
    (family_preserved original closed same started family)

#verify_clean rebind
#verify_clean interface_preserved
#verify_clean fields_preserved
#verify_clean language_preserved
#verify_clean family_preserved
#verify_clean caller_contract
end FormalRV.QParamSpecSys.GuardedNamedTransport
