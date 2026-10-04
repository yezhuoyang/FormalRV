import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership

/-! Wrap a saved body ownership proof without elaborating its concrete footprint again. -/
namespace FormalRV.QParamSpecSys.OwnershipCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceOwnership
set_option autoImplicit false

theorem append_three {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {active : List String} {offset : Nat}
    {a b c tail : SysProg} {front rest : List Region}
    (first : Exposes timing gadgets globals locals active offset (.seq a (.seq b c)) front)
    (last : Exposes timing gadgets globals locals active offset tail rest) :
    Exposes timing gadgets globals locals active offset (.seq a (.seq b (.seq c tail)))
      (front ++ rest) := by
  cases first with
  | seq first remaining =>
      cases remaining with
      | seq second third =>
          simpa only [List.append_assoc] using
            Exposes.seq first (Exposes.seq second (Exposes.seq third last))

def close {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {name : String} {args : List IdxExpr}
    {time : Time} {gadget : SysGadget} {ops : List SysOp}
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (source : Expands gadgets globals locals active offset (.call name args time) ops)
    (child : Block timing gadgets globals (SourceCompletion.arguments globals locals gadget args)
      (name :: active) (SourceCompletion.start globals locals offset time) gadget.body) :
    Block timing gadgets globals locals active offset (.call name args time) where
  regions := [callRegion globals locals offset time gadget args ops]
  source := .call found source child.source child.safe
  safe := List.Pairwise.cons (by intro item member; cases member) List.Pairwise.nil

#verify_clean close
#verify_clean append_three
end FormalRV.QParamSpecSys.OwnershipCall
