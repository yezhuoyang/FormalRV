import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly

/-! Close a primitive callee using saved source, storage and service proofs. Only its one opaque
group and canonical memory summary become runtime caller data. Its source derivation still
contains every primitive child reservation, and the original parent checker must accept them. -/
namespace FormalRV.QParamSpecSys.PrimitiveCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices GadgetServices
set_option autoImplicit false

def parent (globals locals : Bindings) (offset : Nat) (gadget : SysGadget)
    (args : List IdxExpr) (time : Time) (profile : Profile) : Reservation :=
  ⟨SourceCompletion.start globals locals offset time,
    SourceCompletion.start globals locals offset time +
      SourceCompletion.span globals locals gadget args, profile⟩

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {name : String} {args : List IdxExpr}
  {time : Time} {gadget : SysGadget} {ops : List SysOp} {profile : Profile}

def close
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (_spanClosed : exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
      gadget.span.value = true)
    (source : Expands gadgets globals (SourceCompletion.arguments globals locals gadget args)
      (name :: active) (SourceCompletion.start globals locals offset time) gadget.body ops)
    (primitive : PrimitiveSourceAssembly.noCalls gadget.body = true)
    (named : GadgetServiceSpec.readProfile fields name = some profile)
    (proof : CallContractAssembly.LocalProof timing (envOf globals) fields name
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args) ops (ops.map CallMemory.Action.primitive))
    (services : GadgetServices.check timing (envOf globals) extra
      (parent globals locals offset gadget args time profile) ops = true) :
    Block timing gadgets globals fields extra locals active offset (.call name args time) :=
  let group : CertifiedGroup timing (envOf globals) extra :=
    ⟨parent globals locals offset gadget args time profile, ops, services⟩
  ⟨[group], [.call (memorySummary proof.storage proof.memory)],
    .call (group := group) fresh found closed (PrimitiveSourceAssembly.layout source primitive)
      named rfl rfl (PrimitiveServiceGroups.exact_ops _ _ _ _).symm
      (by rw [PrimitiveServiceGroups.parent_eq]; exact services)
      proof.storage proof.memory proof.memoryBound proof.physicalBound proof.returns,
    .cons (.call group name (ops.map CallMemory.Action.primitive)
      proof.storage proof.memory proof.physicalBound) .nil⟩

#verify_clean close
end FormalRV.QParamSpecSys.PrimitiveCallAssembly
