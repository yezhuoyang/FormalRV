import FormalRV.QParamSpecSys.Guarded.GuardedNamedInterface
import FormalRV.QParamSpecSys.Guarded.GuardedCallClock
import FormalRV.QParamSpecSys.Guarded.GuardedNamedBoundary

/-! Bind a saved guarded interface to the same actual source call at any later scope epoch.
The source inventory and all declared resource fields are transported, without invoking the
inventory builder, borrowed scanner, or named resource parser again.
-/
namespace FormalRV.QParamSpecSys.GuardedNamedClock

open FormalRV.System.SysProg Materialize GuardedCallInterface
set_option autoImplicit false

theorem inferred_identities (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    BorrowedInference.infer env (ops.map (ClockTranslation.operation env delta)) =
      BorrowedInference.infer env ops := by
  simp only [BorrowedInference.infer, BorrowedInference.scan, List.foldl_map,
    BorrowedInference.leaf, LifetimeFrame.opened, ClockTranslation.allocation,
    ClockTranslation.workspace, ClockTranslation.used, ClockTranslation.released]

def inferred {env : String → Nat} {ops : List SysOp} {reservation : GadgetServices.Reservation}
    {qubits : Nat} (saved : GuardedInterfaceInference.Certificate env ops reservation qubits)
    (delta : Nat) :
    GuardedInterfaceInference.Certificate env (ops.map (ClockTranslation.operation env delta))
      (ClockTranslation.reservation delta reservation) qubits where
  interface := GuardedCallClock.interface delta saved.interface
  window := congrArg (ClockTranslation.reservation delta) saved.window
  inputs := by
    simpa only [GuardedInterfaceInference.borrowed, inferred_identities] using saved.inputs
  privateOrigins := by
    simpa only [GuardedInterfaceInference.privateKeys, inferred_identities]
      using saved.privateOrigins
  budget := saved.budget
  valid := by
    change (ClockTranslation.frameSummary delta (saved.interface.summary [])).valid = true
    rw [ClockTranslation.summary_valid]
    exact saved.valid
  boundary := by
    simpa only [List.all_map, Function.comp_def, GuardedCallContracts.respects,
      GuardedCallClock.interface, Interface.footprint, LifetimeFrame.touched,
      LifetimeFrame.opened, ClockTranslation.allocation, ClockTranslation.workspace,
      ClockTranslation.used, ClockTranslation.released] using saved.boundary

def shift {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications} {fuel offset : Nat}
    {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    (saved : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time) (delta : Nat) :
    GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel (offset + delta) name args time where
  gadget := saved.gadget
  found := saved.found
  closed := saved.closed
  spanClosed := saved.spanClosed
  fieldsClosed := saved.fieldsClosed
  potential := {
    ops := saved.potential.ops.map (ClockTranslation.operation (envOf globals) delta)
    exact := by
      have epoch : SourceCompletion.start globals locals (offset + delta) time =
          SourceCompletion.start globals locals offset time + delta := by
        simp only [SourceCompletion.start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [epoch, SystemPathClock.execution_inventory_shift]
      exact SystemPathClock.reifies_shift saved.potential.exact (envOf globals) delta }
  budget := saved.budget
  namedBudget := saved.namedBudget
  profile := saved.profile
  namedProfile := saved.namedProfile
  returned := saved.returned
  namedReturn := saved.namedReturn
  duration := saved.duration
  inferred := {
    interface := (inferred saved.inferred delta).interface
    window := by
      simpa only [ClockTranslation.reservation, SourceCompletion.start,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (inferred saved.inferred delta).window
    inputs := (inferred saved.inferred delta).inputs
    privateOrigins := (inferred saved.inferred delta).privateOrigins
    budget := (inferred saved.inferred delta).budget
    valid := (inferred saved.inferred delta).valid
    boundary := (inferred saved.inferred delta).boundary }

theorem interface_exact {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications} {fuel offset : Nat}
    {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    (saved : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time) (delta : Nat) :
    (shift saved delta).inferred.interface =
      GuardedCallClock.interface delta saved.inferred.interface :=
  rfl

theorem source_language {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications} {fuel offset : Nat}
    {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    (saved : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time) (delta : Nat) :
    (shift saved delta).allowed = SystemPathClock.image delta saved.allowed := by
  change SystemExecutionPaths.language gadgets globals fuel _
    (SourceCompletion.start globals locals (offset + delta) time) saved.gadget.body = _
  have start : SourceCompletion.start globals locals (offset + delta) time =
      SourceCompletion.start globals locals offset time + delta := by
    simp only [SourceCompletion.start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [start, SystemPathClock.language_shift]
  rfl

/-- One already proved local family supplies all future epochs. This exports the full local
interface; recursively shifted parent receipts are a separate requirement of hierarchy assembly. -/
theorem family {timing : SysParams} {factories : List VerifiedResources.FactoryFootprint}
    {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications} {fuel offset : Nat}
    {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    (saved : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time)
    (localProof : ∀ trace, saved.allowed trace →
      ∃ protocol, ∃ impl : Implementation timing (envOf globals)
        (VerifiedResources.factoryDemand factories) saved.inferred.interface protocol trace,
          impl.summary.outputs.length = saved.returned) (delta : Nat) :
    ∀ trace, (shift saved delta).allowed trace →
      ∃ protocol, ∃ impl : Implementation timing (envOf globals)
        (VerifiedResources.factoryDemand factories) (shift saved delta).inferred.interface
        protocol trace, impl.summary.outputs.length = (shift saved delta).returned := by
  intro trace allowed
  rw [source_language] at allowed
  obtain ⟨source, permitted, rfl⟩ := allowed
  obtain ⟨protocol, impl, returned⟩ := localProof source permitted
  exact ⟨ClockTranslation.protocol delta protocol, GuardedCallClock.implementation delta impl,
    (GuardedCallClock.returned_count delta impl).trans returned⟩

#verify_clean inferred_identities
#verify_clean inferred
#verify_clean shift
#verify_clean interface_exact
#verify_clean source_language
#verify_clean family

end FormalRV.QParamSpecSys.GuardedNamedClock
