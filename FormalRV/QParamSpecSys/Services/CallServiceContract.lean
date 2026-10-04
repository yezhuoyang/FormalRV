import FormalRV.QParamSpecSys.Services.GadgetServiceSpec

/-! Service contracts for actual source calls, including argument binding and callee span. -/
namespace FormalRV.QParamSpecSys.CallServiceContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize

def callStart (globals locals : Bindings) (offset : Nat) (startTime : Time) : Nat :=
  offset + startTime.toNs (envOf (locals ++ globals))

def calleeBindings (globals locals : Bindings) (gadget : SysGadget) (args : List IdxExpr) : Bindings :=
  gadget.formals.zip (args.map (IdxExpr.eval (envOf (locals ++ globals)))) ++ globals

structure Certificate (timing : SysParams) (extra : MachineContract.Axis → SysOp → Nat)
    (globals locals : Bindings) (gadgets : List SysGadget) (fields : List (String × Nat))
    (active : List String) (offset : Nat) (name : String) (args : List IdxExpr) (startTime : Time) where
  gadget : SysGadget
  found : gadgets.find? (fun gadget ↦ gadget.name == name) = some gadget
  declarations : declarationsOK globals gadgets = true
  spanClosed : exprClosed (calleeBindings globals locals gadget args) gadget.span.value = true
  ops : List SysOp
  source : Expands gadgets globals locals active offset (.call name args startTime) ops
  services : GadgetServiceSpec.AuthoredGroup timing (envOf globals) extra fields name
    (callStart globals locals offset startTime)
    (callStart globals locals offset startTime + gadget.span.toNs
      (envOf (calleeBindings globals locals gadget args))) ops

/-- The canonical expander supplies the exact callee body, never a caller-supplied substitute. -/
def certify (fuel : Nat) (timing : SysParams) (extra : MachineContract.Axis → SysOp → Nat)
    (globals locals : Bindings) (gadgets : List SysGadget) (fields : List (String × Nat))
    (active : List String) (offset : Nat) (name : String) (args : List IdxExpr) (startTime : Time) :
    Option (Certificate timing extra globals locals gadgets fields active offset name args startTime) := do
  if declarations : declarationsOK globals gadgets then
    match found : gadgets.find? (fun gadget ↦ gadget.name == name) with
    | none => none
    | some gadget =>
      if closed : exprClosed (calleeBindings globals locals gadget args) gadget.span.value then
        match expanded : expand gadgets globals fuel locals active offset (.call name args startTime) with
        | none => none
        | some ops =>
          let services ← GadgetServiceSpec.certify timing (envOf globals) extra fields name
            (callStart globals locals offset startTime)
            (callStart globals locals offset startTime + gadget.span.toNs
              (envOf (calleeBindings globals locals gadget args))) ops
          return ⟨gadget, found, declarations, closed, ops, expand_sound expanded, services⟩
      else none
  else none

theorem Certificate.service_bound {timing : SysParams}
    {extra : MachineContract.Axis → SysOp → Nat} {globals locals : Bindings}
    {gadgets : List SysGadget} {fields : List (String × Nat)} {active : List String}
    {offset : Nat} {name : String} {args : List IdxExpr} {startTime : Time}
    (certificate : Certificate timing extra globals locals gadgets fields active offset name args startTime)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing (envOf globals) axis (extra := extra))
      (MachineContract.traceWindows timing (envOf globals) certificate.ops) time ≤
        certificate.services.group.reservation.load axis time :=
  certificate.services.load_bound axis time

#verify_clean Certificate.service_bound
end FormalRV.QParamSpecSys.CallServiceContract
