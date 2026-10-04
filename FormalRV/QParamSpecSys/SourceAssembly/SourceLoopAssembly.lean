import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Total source-loop assembly from one universally quantified body constructor. The number
of instructions, call identities, work and timestamps may depend on the iteration. No body
interpreter or finite list of seed instances is used. Machine admission and physical/protocol
composition remain obligations of the existing resource framework.
-/
namespace FormalRV.QParamSpecSys.SourceLoopAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {binder : String} {first step : Nat} {body : SysProg}

abbrev BodyFamily := (j : Nat) → Block timing gadgets globals fields extra
  ((binder, first + j) :: locals) active (offset + j * step) body

structure Collection (indices : List Nat) where
  groups : Groups timing globals extra
  actions : List CallMemory.Action
  trips : Trips timing gadgets globals fields extra locals active offset binder first step body
    indices groups actions
  registry : Registry timing globals fields extra groups actions

def collect (family : BodyFamily (timing := timing) (gadgets := gadgets) (globals := globals)
    (locals := locals) (fields := fields) (extra := extra) (active := active) (offset := offset)
    (binder := binder) (first := first) (step := step) (body := body)) :
    (indices : List Nat) → Collection (timing := timing) (gadgets := gadgets)
      (globals := globals) (locals := locals) (fields := fields) (extra := extra)
      (active := active) (offset := offset) (binder := binder) (first := first)
      (step := step) (body := body) indices
  | [] => ⟨[], [], .nil, .nil⟩
  | j :: rest =>
    let part := family j
    let tail := collect family rest
    ⟨part.groups ++ tail.groups, part.actions ++ tail.actions,
      .cons part.layout tail.trips, part.registry.append tail.registry⟩

theorem collect_groups (family : BodyFamily (timing := timing) (gadgets := gadgets)
    (globals := globals) (locals := locals) (fields := fields) (extra := extra)
    (active := active) (offset := offset) (binder := binder) (first := first)
    (step := step) (body := body)) (indices : List Nat) :
    (collect family indices).groups = indices.flatMap (fun j ↦ (family j).groups) := by
  induction indices with
  | nil => rfl
  | cons j rest ih => simpa only [collect, List.flatMap_cons] using congrArg (_ ++ ·) ih

theorem collect_actions (family : BodyFamily (timing := timing) (gadgets := gadgets)
    (globals := globals) (locals := locals) (fields := fields) (extra := extra)
    (active := active) (offset := offset) (binder := binder) (first := first)
    (step := step) (body := body)) (indices : List Nat) :
    (collect family indices).actions = indices.flatMap (fun j ↦ (family j).actions) := by
  induction indices with
  | nil => rfl
  | cons j rest ih => simpa only [collect, List.flatMap_cons] using congrArg (_ ++ ·) ih

def assemble {lo hi : IdxExpr} {period : Time}
    (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true)
    (family : BodyFamily (timing := timing) (gadgets := gadgets) (globals := globals)
      (locals := locals) (fields := fields) (extra := extra) (active := active) (offset := offset)
      (binder := binder) (first := lo.eval (envOf (locals ++ globals)))
      (step := period.toNs (envOf (locals ++ globals))) (body := body)) :
    Block timing gadgets globals fields extra locals active offset
      (.forRange binder lo hi period body) :=
  let trips := collect family
    (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
  ⟨trips.groups, trips.actions, .loop closed trips.trips, trips.registry⟩

theorem exact_source {lo hi : IdxExpr} {period : Time}
    (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true)
    (family : BodyFamily (timing := timing) (gadgets := gadgets) (globals := globals)
      (locals := locals) (fields := fields) (extra := extra) (active := active) (offset := offset)
      (binder := binder) (first := lo.eval (envOf (locals ++ globals)))
      (step := period.toNs (envOf (locals ++ globals))) (body := body)) :
    Expands gadgets globals locals active offset (.forRange binder lo hi period body)
      ((assemble closed family).groups.flatMap GadgetServices.CertifiedGroup.ops) :=
  (assemble closed family).layout.expands

#verify_clean collect
#verify_clean collect_groups
#verify_clean collect_actions
#verify_clean assemble
#verify_clean exact_source
end FormalRV.QParamSpecSys.SourceLoopAssembly
