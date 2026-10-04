import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract
import FormalRV.QParamSpecSys.Public.PublicRoutingContract

/-! A public boundary bundles the existing source, opaque-memory and service contracts with
the declared record effects. It closes calls through the existing canonical assembler. No new
resource semantics and no callee interpreter are introduced at the call site. -/
namespace FormalRV.QParamSpecSys.PublicGadgetContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetInterfaceSpec GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {locals : Bindings} {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}

def atCall (declaration : Declaration) (globals locals : Bindings)
    (gadget : SysGadget) (args : List IdxExpr) : Declaration :=
  declaration.instantiate (envOf (SourceCompletion.arguments globals locals gadget args ++ globals))

structure Certificate (publicSpecs : List (String × Declaration))
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) where
  authored : Declaration
  named : publicSpecs.find? (fun item ↦ item.1 == name) = some (name, authored)
  resources : SymbolicCallContract.Contract child
  memory : Matches (atCall authored globals locals gadget args) (envOf globals)
    (memorySummary resources.proof.storage resources.proof.memory)
  routing : PublicRoutingContract.Admitted timing (envOf globals) child.actions
  protocol : PublicProtocolContract.Certificate (atCall authored globals locals gadget args)
    timing (envOf globals) (SourceCompletion.start globals locals offset time)
    (SourceCompletion.start globals locals offset time + SourceCompletion.span globals locals gadget args)
    (child.groups.flatMap CertifiedGroup.ops)

/-- The canonical source assembler receives the saved resource proof by reference. -/
def close {publicSpecs : List (String × Declaration)}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (certificate : Certificate publicSpecs child) :
    Block timing gadgets globals fields extra locals active offset (.call name args time) :=
  SymbolicCallContract.closeProved fresh found closed spanClosed child certificate.resources

/-- Every internal reservation fits the named parent envelope on every service axis.
The caller then sums these envelopes against its actual machine supply. -/
theorem Certificate.services {publicSpecs : List (String × Declaration)}
    {child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body}
    (certificate : Certificate publicSpecs child) (axis : MachineContract.Axis) (t : Nat) :
    load child.groups axis t ≤ certificate.resources.profile.capacity axis := by
  have admitted := certificate.resources.admitted
  simp only [ReservationAdmission.parentFits, Bool.and_eq_true] at admitted
  exact ReservationAdmission.fits_sound admitted.2 axis t

#verify_clean close
#verify_clean Certificate.services
end FormalRV.QParamSpecSys.PublicGadgetContract
