import FormalRV.QParamSpecSys.SourceAssembly.BoundedOwnership
import FormalRV.QParamSpecSys.SourceChecks.OwnershipCall
import FormalRV.QParamSpecSys.SourceAssembly.SourceOwnershipClock

/-! Reuse a saved nested source-ownership proof at a call boundary or a later epoch.
The caller sees one bounded region, regardless of the size of the saved body. -/
namespace FormalRV.QParamSpecSys.BoundedOwnershipCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def close {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {name : String} {args : List IdxExpr}
    {time : Time} {gadget : SysGadget} {ops : List SysOp}
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (source : Expands gadgets globals locals active offset (.call name args time) ops)
    (child : SourceOwnership.Block timing gadgets globals
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) :
    BoundedOwnership.Block timing gadgets globals locals active offset (.call name args time)
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args) where
  ownership := OwnershipCall.close found source child
  bounds := by
    intro region member
    rw [List.mem_singleton.mp member]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _⟩

def shift {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset lower upper : Nat} {program : SysProg}
    (saved : BoundedOwnership.Block timing gadgets globals locals active offset program lower upper)
    (delta : Nat) : BoundedOwnership.Block timing gadgets globals locals active (offset+delta)
      program (lower+delta) (upper+delta) where
  ownership := SourceOwnershipClock.block saved.ownership delta
  bounds := SourceOwnershipClock.bounds delta saved.bounds

#verify_clean close
#verify_clean shift
end FormalRV.QParamSpecSys.BoundedOwnershipCall
