import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! A new enclosing wrapper can extend a saved call stack when its name is not
an existing callee. Group data, actions, and local execution certificates stay unchanged. -/
namespace FormalRV.QParamSpecSys.SourceStackExtension
open FormalRV.System.SysProg Materialize SourceServices
set_option autoImplicit false

theorem layout {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action} (suffix : List String)
    (apart : ∀ gadget ∈ gadgets, suffix.contains gadget.name = false)
    (saved : Layout timing gadgets globals fields extra locals active offset body groups actions) :
    Layout timing gadgets globals fields extra locals (active ++ suffix) offset body groups actions := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        SourceServices.Trips timing gadgets globals fields extra locals (active ++ suffix) offset
          binder first step body indices groups actions) with
  | skip => exact .skip
  | nil => exact .nil
  | op closed actual => exact .op closed actual
  | seq _ _ first second => exact .seq first second
  | loop closed _ children => exact .loop closed children
  | cons _ _ first second => exact .cons first second
  | @call locals active offset name args time gadget actions children group fresh found closed _
      named start finish exactOps fits storage memory bound physical returns child =>
    have allowed := apart _ (List.mem_of_find?_eq_some found)
    have namedGadget := List.find?_some found
    simp only [beq_iff_eq] at namedGadget
    rw [namedGadget] at allowed
    have safe : (active ++ suffix).contains name = false := by
      simp only [List.contains_append, fresh, allowed, Bool.false_or]
    exact .call safe found closed child
      named start finish exactOps fits storage memory bound physical returns

def block {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {body : SysProg} (suffix : List String)
    (apart : ∀ gadget ∈ gadgets, suffix.contains gadget.name = false)
    (saved : Block timing gadgets globals fields extra locals active offset body) :
    Block timing gadgets globals fields extra locals (active ++ suffix) offset body :=
  ⟨saved.groups, saved.actions, layout suffix apart saved.layout, saved.registry⟩

#verify_clean layout
#verify_clean block
end FormalRV.QParamSpecSys.SourceStackExtension
