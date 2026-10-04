import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates

/-! Extend a library's named resource specifications without replaying its proofs.
Only declarations of gadgets already in the library must retain their budgets,
return counts and service profiles. New wrappers can add their own declarations. -/
namespace FormalRV.QParamSpecSys.SourceFieldExtension
open FormalRV.System.SysProg Materialize SourceServices
set_option autoImplicit false

def storage {timing : SysParams} {env : String → Nat} {before after : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env before name start finish ops)
    (budget : AuthoredResourceSpec.readBudget after (name ++ "_") =
      AuthoredResourceSpec.readBudget before (name ++ "_"))
    (returns : CallLifetimeContract.returnCount after name =
      CallLifetimeContract.returnCount before name) :
    CallLifetimeContract.Certificate timing env after name start finish ops :=
  {saved with named := budget.trans saved.named, namedReturn := returns.trans saved.namedReturn}

def Compatible (gadgets : List SysGadget) (before after : List (String × Nat)) : Prop :=
  ∀ name gadget, gadgets.find? (fun g ↦ g.name == name) = some gadget →
    AuthoredResourceSpec.readBudget after (name ++ "_") =
      AuthoredResourceSpec.readBudget before (name ++ "_") ∧
    CallLifetimeContract.returnCount after name = CallLifetimeContract.returnCount before name ∧
    GadgetServiceSpec.readProfile after name = GadgetServiceSpec.readProfile before name

def endpoints {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish first last : Nat} {ops : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (entry : first = start) (exit : last = finish) :
    CallLifetimeContract.Certificate timing env fields name first last ops :=
  CallContractCoordinates.interval saved first last entry exit

theorem layout {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {before after : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action} (same : Compatible gadgets before after)
    (saved : Layout timing gadgets globals before extra locals active offset body groups actions) :
    Layout timing gadgets globals after extra locals active offset body groups actions := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        SourceServices.Trips timing gadgets globals after extra locals active offset binder
          first step body indices groups actions) with
  | skip => exact .skip
  | nil => exact .nil
  | op closed actual => exact .op closed actual
  | seq _ _ first second => exact .seq first second
  | loop closed _ children => exact .loop closed children
  | cons _ _ first second => exact .cons first second
  | call fresh found closed _ named start finish exactOps fits saved memory bound physical returns child =>
    have compatible := same _ _ found
    exact .call fresh found closed child (compatible.2.2.trans named) start finish exactOps fits
      (storage saved compatible.1 compatible.2.1) memory bound physical returns

theorem registry {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields extra locals active offset body groups actions) :
    Nonempty (Registry timing globals fields extra groups actions) := by
  induction saved using Layout.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ groups actions _ ↦
        Nonempty (Registry timing globals fields extra groups actions)) with
  | skip => exact ⟨.nil⟩
  | nil => exact ⟨.nil⟩
  | op closed actual => exact ⟨.cons (.primitive _ _ actual) .nil⟩
  | seq _ _ first second => exact ⟨first.some.append second.some⟩
  | loop closed _ children => exact children
  | cons _ _ first second => exact ⟨first.some.append second.some⟩
  | call fresh found closed _ named start finish exactOps fits saved memory bound physical returns child =>
    let moved := endpoints saved start finish
    have ledger : moved.ledger = saved.ledger := rfl
    have entry := EntryEvidence.call (fields := fields) _ _ _ moved memory (ledger ▸ physical)
    simpa only [memorySummary, start, finish, ledger] using Nonempty.intro (Registry.cons entry .nil)

noncomputable def block {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {before after : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {active : List String} {offset : Nat}
    {body : SysProg} (same : Compatible gadgets before after)
    (saved : Block timing gadgets globals before extra locals active offset body) :
    Block timing gadgets globals after extra locals active offset body :=
  ⟨saved.groups, saved.actions, layout same saved.layout, (registry (layout same saved.layout)).some⟩

#verify_clean storage
#verify_clean endpoints
#verify_clean layout
#verify_clean registry
#verify_clean block
end FormalRV.QParamSpecSys.SourceFieldExtension
