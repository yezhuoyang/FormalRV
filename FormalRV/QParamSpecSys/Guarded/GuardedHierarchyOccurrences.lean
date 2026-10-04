import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy

/-! Compose indexed, already-proved recursive source occurrences while keeping their exact
boundary entries. This is structural list composition; neither local executions nor the
combinations of possible guard paths are enumerated by the proof.
-/
namespace FormalRV.QParamSpecSys.GuardedHierarchyOccurrences
open FormalRV.System.SysProg Materialize SystemInstrumentTrace
open GuardedBoundaryAssembly GuardedBoundaryHierarchy
set_option autoImplicit false

theorem selected {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
    {fuel offset : Nat} {binder : String} {first step : Nat} {body : SysProg}
    (events : Nat → List Event) (entries : Nat → List (Entry timing (envOf globals) extra))
    (indices : List Nat)
    (localProof : ∀ j ∈ indices,
      Layout timing gadgets globals specs extra fuel ((binder, first + j) :: locals)
        (offset + j * step) body (events j) (entries j)) :
    Trips timing gadgets globals specs extra fuel locals offset binder first step body indices
      (indices.flatMap events) (indices.flatMap entries) := by
  induction indices with
  | nil => exact .nil
  | cons j rest ih =>
      exact .cons (localProof j (by simp))
        (ih (fun k member ↦ localProof k (by simp [member])))

#verify_clean selected
end FormalRV.QParamSpecSys.GuardedHierarchyOccurrences
