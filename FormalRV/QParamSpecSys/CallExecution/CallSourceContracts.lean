import FormalRV.QParamSpecSys.CallExecution.CallMixedExecution

/-! Recover callee contracts from canonical source admission, keeping positional association.
Repeated calls are not collapsed by name; each loop occurrence retains its own instantiated body.
-/
namespace FormalRV.QParamSpecSys.CallSourceContracts
open FormalRV.System.SysProg SourceServices Materialize GadgetServices CallMixedExecution
set_option autoImplicit false

def Associated {timing : SysParams} {env : String → Nat}
    {extra : MachineContract.Axis → SysOp → Nat} (fields : List (String × Nat))
    (group : CertifiedGroup timing env extra) (action : CallMemory.Action) : Prop :=
  match action with
  | .primitive op => group.ops = [op]
  | .call summary => ∃ contract : Contract timing env,
      contract.fields = fields ∧ contract.ops = group.ops ∧ contract.summary = summary ∧
      contract.start = group.reservation.startNs ∧
      contract.finish = group.reservation.finishNs ∧
      contract.memory.final.peak ≤ contract.storage.budget.qubits

/-- Every admitted immediate call carries its actual callee proof, including nested reservations. -/
theorem layout_contracts {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {active : List String}
    {offset : Nat} {program : SysProg} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action}
    (layout : SourceServices.Layout timing gadgets globals fields extra locals active offset
      program groups actions) : List.Forall₂ (Associated fields) groups actions := by
  induction layout using SourceServices.Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        List.Forall₂ (Associated fields) groups actions) with
  | skip => exact .nil
  | op closed actual => exact .cons actual .nil
  | seq _ _ first second => exact matching_append first second
  | loop closed trips ih => exact ih
  | call fresh found closed body named start finish exactOps childReservations
      storage memory memoryBound physicalBound memoryReturns ih =>
    exact .cons ⟨⟨_, _, _, _, _, _, storage, memory, physicalBound⟩,
      rfl, rfl, rfl, start.symm, finish.symm, memoryBound⟩ .nil
  | nil => exact .nil
  | cons _ _ first second => exact matching_append first second

#verify_clean layout_contracts
end FormalRV.QParamSpecSys.CallSourceContracts
