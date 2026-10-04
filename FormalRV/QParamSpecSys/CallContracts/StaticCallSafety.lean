import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Caller-stack admission over source definitions, independent of loop trip counts.
The checked safety proof changes only the active-stack index of an existing source layout;
all physical operations, service groups, opaque actions and their registry are reused.
-/
namespace FormalRV.QParamSpecSys.StaticCallSafety
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

inductive Safe (gadgets : List SysGadget) : List String → SysProg → Prop where
  | skip {active} : Safe gadgets active .skip
  | op {active op} : Safe gadgets active (.op op)
  | seq {active a b} : Safe gadgets active a → Safe gadgets active b →
      Safe gadgets active (.seq a b)
  | loop {active binder lo hi period body} : Safe gadgets active body →
      Safe gadgets active (.forRange binder lo hi period body)
  | call {active name args time gadget} (fresh : active.contains name = false)
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (body : Safe gadgets (name :: active) gadget.body) :
      Safe gadgets active (.call name args time)

def check (gadgets : List SysGadget) : Nat → List String → SysProg → Bool
  | 0, _, _ => false
  | fuel + 1, active, program => match program with
    | .skip | .op _ => true
    | .seq a b => check gadgets fuel active a && check gadgets fuel active b
    | .forRange _ _ _ _ body => check gadgets fuel active body
    | .guard _ _ => false
    | .call name _ _ => !active.contains name &&
        match gadgets.find? (fun g ↦ g.name == name) with
        | none => false
        | some gadget => check gadgets fuel (name :: active) gadget.body

theorem check_sound {gadgets : List SysGadget} {fuel : Nat} {active : List String}
    {program : SysProg} (accepted : check gadgets fuel active program = true) :
    Safe gadgets active program := by
  induction fuel generalizing active program with
  | zero => simp [check] at accepted
  | succ fuel ih =>
    cases program with
    | skip => exact .skip
    | op op => exact .op
    | seq a b =>
        simp only [check, Bool.and_eq_true] at accepted
        exact .seq (ih accepted.1) (ih accepted.2)
    | forRange binder lo hi period body => exact .loop (ih accepted)
    | guard reads body => simp [check] at accepted
    | call name args time =>
        simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at accepted
        cases found : gadgets.find? (fun g ↦ g.name == name) with
        | none => simp [found] at accepted
        | some gadget =>
            exact .call accepted.1 found (ih (by simpa [found] using accepted.2))

theorem layout {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (source :
      Layout timing gadgets globals fields extra locals active offset program groups actions) :
    ∀ {target}, Safe gadgets target program →
      Layout timing gadgets globals fields extra locals target offset program groups actions := by
  induction source using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        ∀ {target}, Safe gadgets target body →
          SourceServices.Trips timing gadgets globals fields extra locals target offset binder
            first step body indices groups actions) with
  | skip => intro _ _; exact .skip
  | op closed actual => intro _ _; exact .op closed actual
  | seq a b ih₁ ih₂ =>
      intro target safe
      cases safe with
      | seq sa sb => exact .seq (ih₁ sa) (ih₂ sb)
  | loop closed trips ih =>
      intro target safe
      cases safe with
      | loop body => exact .loop closed (ih body)
  | call fresh found closed body named start finish exactOps admitted storage memory
      memoryBound physicalBound returns ih =>
      intro target safe
      cases safe with
      | call fresh' found' body' =>
          have same := Option.some.inj (found.symm.trans found')
          subst same
          exact .call fresh' found closed (ih body') named start finish exactOps admitted
            storage memory memoryBound physicalBound returns
  | nil => exact .nil
  | cons first rest ih₁ ih₂ =>
      rename_i target safe
      exact .cons (ih₁ safe) (ih₂ safe)

def rebase {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active target : List String} {offset : Nat} {program : SysProg}
    (source : Block timing gadgets globals fields extra locals active offset program)
    (safe : Safe gadgets target program) :
    Block timing gadgets globals fields extra locals target offset program :=
  ⟨source.groups, source.actions, layout source.layout safe, source.registry⟩

theorem groups_preserved {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {active target : List String}
    {offset : Nat} {program : SysProg}
    (source : Block timing gadgets globals fields extra locals active offset program)
    (safe : Safe gadgets target program) : (rebase source safe).groups = source.groups := rfl

#verify_clean check_sound
#verify_clean layout
#verify_clean rebase
#verify_clean groups_preserved
end FormalRV.QParamSpecSys.StaticCallSafety
