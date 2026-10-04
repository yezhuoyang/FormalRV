import FormalRV.QParamSpecSys.SourceAssembly.SourceActionProjection

/-! A source-linked primitive phase reuses its saved operation list. This rule refuses any
opaque call, so it cannot erase a gadget boundary while assembling a mixed caller proof. -/
namespace FormalRV.QParamSpecSys.SourcePrimitiveProjection
open FormalRV.System.SysProg Materialize SourceServices SourceFamilyAssembly
set_option autoImplicit false

def isPrimitive : CallMemory.Action → Bool
  | .primitive _ => true
  | .call _ => false

theorem all_primitive (globals : Bindings) (calls : SourceActionProjection.Calls)
    (program : SysProg) (free : LocalCallCompletion.usesOnly (fun _ ↦ false) program = true) :
    ∀ locals epoch, (SourceActionProjection.actions globals calls locals epoch program).all
      isPrimitive = true := by
  induction program with
  | skip | op | guard => intros; rfl
  | call => contradiction
  | seq a b left right =>
      have parts := Bool.and_eq_true_iff.mp free
      intro locals epoch
      simp only [SourceActionProjection.actions, List.all_append,
        left parts.1, right parts.2, Bool.and_self]
  | forRange binder lo hi period body ih =>
      intro locals epoch
      simp only [SourceActionProjection.actions, List.all_flatMap]
      apply List.all_eq_true.mpr
      intro i _
      exact ih free _ _

theorem registry {timing : SysParams} {globals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action} (saved : Registry timing globals fields extra groups actions)
    (primitive : actions.all isPrimitive = true) : saved.isPrimitive = true := by
  induction saved with
  | nil => rfl
  | cons entry tail ih =>
      cases entry with
      | primitive => exact ih primitive
      | call => contradiction

theorem exact {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {allowed : String → Bool}
    (family : Family timing gadgets globals fields extra allowed) (calls : SourceActionProjection.Calls)
    (localProof : ∀ locals active offset name args time accepted source,
      (family locals active offset name args time accepted source).actions =
        calls locals offset name args time)
    {program : SysProg} {locals : Bindings} {active : List String} {epoch : Nat} {ops : List SysOp}
    (selected : LocalCallCompletion.usesOnly allowed program = true)
    (free : LocalCallCompletion.usesOnly (fun _ ↦ false) program = true)
    (source : Expands gadgets globals locals active epoch program ops) :
    SourceActionProjection.actions globals calls locals epoch program =
      ops.map CallMemory.Action.primitive := by
  let block := assemble family program locals active epoch selected ⟨ops, source⟩
  have projected := SourceActionProjection.exact family calls localProof program locals active epoch
    selected ⟨ops, source⟩
  have primitive : block.actions.all isPrimitive = true := by
    rw [projected]
    exact all_primitive globals calls program free locals epoch
  rw [← projected, block.registry.primitive_actions (registry block.registry primitive),
    SourceFamilyAssembly.exact_ops family selected source]

#verify_clean all_primitive
#verify_clean registry
#verify_clean exact
end FormalRV.QParamSpecSys.SourcePrimitiveProjection
