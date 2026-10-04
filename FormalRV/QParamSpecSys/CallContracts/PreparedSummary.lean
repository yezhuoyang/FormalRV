import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-! Reuse a proved canonical opaque summary without scanning the child operations again. -/
namespace FormalRV.QParamSpecSys.SymbolicCallContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission CallContractAssembly
set_option autoImplicit false

def closeSummary {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {name : String} {args : List IdxExpr}
    {time : Time} {gadget : SysGadget}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (contract : Contract child) (summary : CallMemory.Summary)
    (exactSummary : summary = memorySummary contract.proof.storage contract.proof.memory) :
    Block timing gadgets globals fields extra locals active offset (.call name args time) := by
  let group := composed child.groups _ contract.admitted
  let proof := contract.proof
  refine ⟨[group], [.call summary], ?_, ?_⟩
  · rw [exactSummary]
    exact .call (group := group) fresh found closed child.layout contract.named rfl rfl rfl
      contract.admitted proof.storage proof.memory proof.memoryBound proof.physicalBound
      proof.returns
  · refine .cons (action := .call summary) ?_ .nil
    rw [exactSummary]
    exact .call group name child.actions proof.storage proof.memory proof.physicalBound

#verify_clean closeSummary
end FormalRV.QParamSpecSys.SymbolicCallContract
