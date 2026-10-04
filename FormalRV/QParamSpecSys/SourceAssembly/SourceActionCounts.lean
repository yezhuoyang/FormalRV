import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Count the immediate caller obligations without expanding a callee. The equation is proved
for the canonical layout, so missing calls or replacing them with primitives cannot pass. -/
namespace FormalRV.QParamSpecSys.SourceActionCounts
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

def count (calls : Bool) (globals : Bindings) : Bindings → SysProg → Nat
  | _, .skip | _, .guard _ _ => 0
  | _, .op _ => if calls then 0 else 1
  | _, .call _ _ _ => if calls then 1 else 0
  | locals, .seq a b => count calls globals locals a + count calls globals locals b
  | locals, .forRange binder lo hi _ body =>
      let first := lo.eval (envOf (locals ++ globals))
      ((List.range (hi.eval (envOf (locals ++ globals))-first)).map
        (fun j ↦ count calls globals ((binder, first+j) :: locals) body)).sum

def weight (calls : Bool) : CallMemory.Action → Nat
  | .primitive _ => if calls then 0 else 1
  | .call _ => if calls then 1 else 0

theorem exact {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (layout : Layout timing gadgets globals fields extra locals active offset program groups actions)
    (calls : Bool) : (actions.map (weight calls)).sum = count calls globals locals program := by
  induction layout using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        (actions.map (weight calls)).sum = (indices.map
          (fun j ↦ count calls globals ((binder, first+j) :: locals) body)).sum) with
  | skip => rfl
  | op | call => simp [weight, count]
  | seq _ _ first second => simp only [List.map_append, List.sum_append, first, second, count]
  | loop _ _ trips => exact trips
  | nil => rfl
  | cons _ _ first second =>
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, first, second]

theorem length_eq (actions : List CallMemory.Action) :
    actions.length = (actions.map (weight false)).sum + (actions.map (weight true)).sum := by
  induction actions with
  | nil => rfl
  | cons action rest ih => cases action <;> simp [weight, ih, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]

theorem size {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (layout : Layout timing gadgets globals fields extra locals active offset program groups actions) :
    actions.length = count false globals locals program + count true globals locals program := by
  rw [length_eq, exact layout false, exact layout true]

#verify_clean exact
#verify_clean length_eq
#verify_clean size
end FormalRV.QParamSpecSys.SourceActionCounts
