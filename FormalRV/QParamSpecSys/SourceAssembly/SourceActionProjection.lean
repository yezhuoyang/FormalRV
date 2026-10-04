import FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly

/-! A compact memory plan for the caller, proved equal to canonical source admission actions.
The projection only visits caller syntax. The equality for each opaque call must come from
its implementation contract; an unproved numerical summary cannot be substituted. -/
namespace FormalRV.QParamSpecSys.SourceActionProjection
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices SourceFamilyAssembly
set_option autoImplicit false

abbrev Calls := Bindings → Nat → String → List IdxExpr → Time → List CallMemory.Action

def actions (globals : Bindings) (calls : Calls) : Bindings → Nat → SysProg → List CallMemory.Action
  | _, _, .skip | _, _, .guard _ _ => []
  | locals, offset, .op op => [.primitive (instantiateOp (locals ++ globals) offset op)]
  | locals, offset, .call name args time => calls locals offset name args time
  | locals, offset, .seq a b => actions globals calls locals offset a ++
      actions globals calls locals offset b
  | locals, offset, .forRange binder lo hi period body =>
      let first := lo.eval (envOf (locals ++ globals))
      (List.range (hi.eval (envOf (locals ++ globals))-first)).flatMap (fun j ↦
        actions globals calls ((binder, first+j) :: locals)
          (offset+j*period.toNs (envOf (locals ++ globals))) body)

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {allowed : String → Bool}

theorem exact (family : Family timing gadgets globals fields extra allowed) (calls : Calls)
    (localProof : ∀ locals active offset name args time accepted source,
      (family locals active offset name args time accepted source).actions =
        calls locals offset name args time) (program : SysProg) :
    ∀ locals active offset accepted source,
      (assemble family program locals active offset accepted source).actions =
        actions globals calls locals offset program := by
  induction program with
  | skip | op => intros; rfl
  | guard => intro _ _ _ _ source; exact (no_guard source).elim
  | call => intros; apply localProof
  | seq a b left right =>
      intro locals active offset accepted source
      simp only [assemble, SourceFamilyAssembly.sequence, actions]
      rw [left, right]
  | forRange binder lo hi period body ih =>
      intro locals active offset accepted source
      simp only [assemble, actions]
      rw [collect_actions]
      apply List.flatMap_congr
      intro i member
      rw [dif_pos (List.mem_range.mp member)]
      exact ih _ _ _ _ _

#verify_clean exact
end FormalRV.QParamSpecSys.SourceActionProjection
