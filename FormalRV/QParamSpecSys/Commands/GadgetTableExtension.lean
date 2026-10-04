import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Add a proved wrapper gadget to a library without reopening existing proofs.
Every previously resolved name must retain the exact same definition; shadowing
is not permitted. Source expansions, layouts and registries reuse their data. -/
namespace FormalRV.QParamSpecSys.GadgetTableExtension
open FormalRV.System.SysProg Materialize SourceServices
set_option autoImplicit false

def Preserves (before after : List SysGadget) : Prop :=
  ∀ name gadget, before.find? (fun g ↦ g.name == name) = some gadget →
    after.find? (fun g ↦ g.name == name) = some gadget

theorem expands {before after : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {body : SysProg} {ops : List SysOp}
    (same : Preserves before after) (saved : Expands before globals locals active offset body ops) :
    Expands after globals locals active offset body ops := by
  induction saved using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        Trips after globals locals active offset binder first step body indices ops) with
  | skip => exact .skip
  | op closed => exact .op closed
  | seq _ _ left right => exact .seq left right
  | loop closed _ trips => exact .loop closed trips
  | call fresh found closed _ child => exact .call fresh (same _ _ found) closed child
  | nil => exact .nil
  | cons _ _ head tail => exact .cons head tail

theorem layout {timing : SysParams} {before after : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action} (same : Preserves before after)
    (saved : Layout timing before globals fields extra locals active offset body groups actions) :
    Layout timing after globals fields extra locals active offset body groups actions := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        SourceServices.Trips timing after globals fields extra locals active offset binder
          first step body indices groups actions) with
  | skip => exact .skip
  | nil => exact .nil
  | op closed actual => exact .op closed actual
  | seq _ _ first second => exact .seq first second
  | loop closed _ children => exact .loop closed children
  | cons _ _ first second => exact .cons first second
  | call fresh found closed _ named start finish exactOps fits storage memory bound physical returns child =>
    exact .call fresh (same _ _ found) closed child named start finish exactOps fits
      storage memory bound physical returns

def block {timing : SysParams} {before after : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg}
    (same : Preserves before after)
    (saved : Block timing before globals fields extra locals active offset body) :
    Block timing after globals fields extra locals active offset body :=
  ⟨saved.groups, saved.actions, layout same saved.layout, saved.registry⟩

#verify_clean expands
#verify_clean layout
#verify_clean block
end FormalRV.QParamSpecSys.GadgetTableExtension
