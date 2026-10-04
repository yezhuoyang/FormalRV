import FormalRV.QParamSpecSys.Materialize.PrimitiveSourcePrefix
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups

/-! Add a primitive prefix to a saved structured suffix using the canonical source
layout and registry. Callee implementations and loop bodies remain in the suffix proof. -/
namespace FormalRV.QParamSpecSys.PrimitivePrefixAssembly
open FormalRV.System.SysProg Materialize PrimitiveServiceGroups
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {tail : SysProg}

theorem layout (ops : List SysOp)
    (closed : ∀ op ∈ ops, opClosed (locals ++ globals) op = true)
    (suffix : SourceServices.Block timing gadgets globals fields extra locals active offset tail) :
    SourceServices.Layout timing gadgets globals fields extra locals active offset
      (PrimitiveSourcePrefix.attach ops tail)
      (groups timing (envOf globals) extra (ops.map (instantiateOp (locals ++ globals) offset)) ++ suffix.groups)
      ((ops.map (instantiateOp (locals ++ globals) offset)).map CallMemory.Action.primitive ++ suffix.actions) := by
  induction ops with
  | nil => exact suffix.layout
  | cons op ops ih =>
    have first : SourceServices.Layout timing gadgets globals fields extra locals active offset (.op op)
        [group timing (envOf globals) extra (instantiateOp (locals ++ globals) offset op)]
        [.primitive (instantiateOp (locals ++ globals) offset op)] := .op (closed op List.mem_cons_self) rfl
    simpa only [PrimitiveSourcePrefix.attach, List.foldr_cons, groups, List.map_cons,
      List.cons_append, List.nil_append] using
      SourceServices.Layout.seq first (ih (fun op member ↦ closed op (List.mem_cons_of_mem _ member)))

def block (ops : List SysOp)
    (closed : ∀ op ∈ ops, opClosed (locals ++ globals) op = true)
    (suffix : SourceServices.Block timing gadgets globals fields extra locals active offset tail) :
    SourceServices.Block timing gadgets globals fields extra locals active offset
      (PrimitiveSourcePrefix.attach ops tail) :=
  ⟨groups timing (envOf globals) extra (ops.map (instantiateOp (locals ++ globals) offset)) ++ suffix.groups,
    ((ops.map (instantiateOp (locals ++ globals) offset)).map CallMemory.Action.primitive) ++ suffix.actions,
    layout ops closed suffix,
    (registry timing globals fields extra (ops.map (instantiateOp (locals ++ globals) offset))).append suffix.registry⟩

#verify_clean layout
#verify_clean block
end FormalRV.QParamSpecSys.PrimitivePrefixAssembly
