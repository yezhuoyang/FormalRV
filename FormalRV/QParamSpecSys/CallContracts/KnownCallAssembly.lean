import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-! Total assembly from already proved local obligations. In contrast to the executable
fallback, projections from this block do not rerun parentFits or a lifetime interpreter.
The constructor is the existing Layout.call and retains every boundary premise. -/
namespace FormalRV.QParamSpecSys.KnownCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission
set_option autoImplicit false

def close {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) && exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (profile : Profile)
    (named : GadgetServiceSpec.readProfile fields name = some profile)
    (admitted : parentFits child.groups
      ⟨SourceCompletion.start globals locals offset time,
        SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args, profile⟩ = true)
    (proof : CallContractAssembly.LocalProof timing (envOf globals) fields name
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args)
      (child.groups.flatMap CertifiedGroup.ops) child.actions) :
    Block timing gadgets globals fields extra locals active offset (.call name args time) :=
  SymbolicCallContract.closeProved fresh found closed spanClosed child
    ⟨proof, profile, named, admitted⟩

#verify_clean close

theorem agrees_with_checker {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) && exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (profile : Profile)
    (named : GadgetServiceSpec.readProfile fields name = some profile)
    (admitted : parentFits child.groups
      ⟨SourceCompletion.start globals locals offset time,
        SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args, profile⟩ = true)
    (proof : CallContractAssembly.LocalProof timing (envOf globals) fields name
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args)
      (child.groups.flatMap CertifiedGroup.ops) child.actions) :
    CallContractAssembly.closeBody fresh found closed child proof =
      some (close fresh found closed spanClosed child profile named admitted proof) := by
  exact SymbolicCallContract.closeProved_accepted fresh found closed spanClosed child
    ⟨proof, profile, named, admitted⟩

#verify_clean agrees_with_checker
end FormalRV.QParamSpecSys.KnownCallAssembly
