import FormalRV.QParamSpecSys.Guarded.GuardedBoundarySource

/-! Use the actual executor gadget table as the boundary planner's call language. Named
argument snapshots and resource clauses are resolved before local implementation families
are registered. The source planner never substitutes a caller-provided unrelated language.
-/
namespace FormalRV.QParamSpecSys.GuardedNamedBoundary
open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface GuardedBoundaryAssembly
set_option autoImplicit false

def callLanguages (gadgets : List SysGadget) (globals : Bindings) (fuel : Nat) : CallLanguages :=
  fun name args start ↦
    match gadgets.find? (fun gadget ↦ gadget.name == name) with
    | none => fun _ ↦ False
    | some gadget =>
        if args.length = gadget.formals.length then
          SystemExecutionPaths.language gadgets globals fuel
            (envOf (gadget.formals.zip args ++ globals)) start gadget.body
        else fun _ ↦ False

theorem source_table (gadgets : List SysGadget) (globals : Bindings) (fuel : Nat)
    (scope : String → Nat) (offset : Nat) (program : SysProg) :
    SystemExecutionPaths.language gadgets globals (fuel + 1) scope offset program =
      paths (callLanguages gadgets globals fuel) scope offset program := rfl

variable {gadgets : List SysGadget} {globals locals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {fuel offset : Nat} {name : String}
  {args : List FormalRV.QEC.Parametric.IdxExpr} {time : Time}

theorem named_language
    (contract : GuardedNamedInterface.Certificate gadgets globals locals specs fuel offset name args time) :
    callLanguages gadgets globals fuel name
      (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
      (SourceCompletion.start globals locals offset time) = contract.allowed := by
  unfold callLanguages
  rw [contract.found]
  have arity : args.length = contract.gadget.formals.length := by
    have checked := contract.closed
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    exact checked.1.1
  simp only [List.length_map, if_pos arity]
  rfl

/-- A registered local family supplies full fixed interfaces and actual branch returns.
Its accepted named source contract determines the planner's call leaf automatically. -/
def named_call {timing : SysParams}
    {extra : MachineContract.Axis → SysOp → Nat}
    (contract : GuardedNamedInterface.Certificate gadgets globals locals specs fuel offset name args time)
    (localProof : ∀ trace, contract.allowed trace →
      ∃ protocol, ∃ implementation : Implementation timing (envOf globals) extra
        contract.inferred.interface protocol trace,
          implementation.summary.outputs.length = contract.returned) :
    Callee timing (envOf globals) extra (callLanguages gadgets globals fuel name
      (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
      (SourceCompletion.start globals locals offset time)) := by
  refine ⟨contract.inferred.interface, contract.returned, ?_⟩
  rw [named_language contract]
  exact localProof

theorem actual_source {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {bindings : Bindings} {program : SysProg}
    (plan : GuardedBoundarySource.Plan timing (envOf globals) extra
      (callLanguages gadgets globals fuel) bindings offset program) :
    Contract timing (envOf globals) extra
      (SystemExecutionPaths.language gadgets globals (fuel + 1) (envOf bindings) offset program) := by
  rw [source_table]
  exact plan.assemble

#verify_clean source_table
#verify_clean named_language
#verify_clean named_call
#verify_clean actual_source
end FormalRV.QParamSpecSys.GuardedNamedBoundary
