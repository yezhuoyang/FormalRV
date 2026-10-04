import FormalRV.QParamSpecSys.CallContracts.CompositeScope
import FormalRV.QParamSpecSys.CallContracts.QuantifiedCallSynthesis

/-! Construct caller-independent composite providers from normalized arguments and start time.
The adapter handles actual caller bindings, argument expressions, and active stacks. A provider
still proves its implementation; changed work cannot be justified by a fixed-trace sample.
-/
namespace FormalRV.QParamSpecSys.ResolvedCallFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices GadgetServices
set_option autoImplicit false

structure Implementation (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat)
    (gadget : SysGadget) (arguments : Bindings) (start : Nat) where
  block : Block timing gadgets globals fields extra arguments [gadget.name] start gadget.body
  proof : CallContractAssembly.LocalProof timing (envOf globals) fields gadget.name start
    (start + gadget.span.toNs (envOf (arguments ++ globals)))
    (block.groups.flatMap CertifiedGroup.ops) block.actions

structure Provider (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat) where
  gadget : SysGadget
  found : gadgets.find? (fun g ↦ g.name == gadget.name) = some gadget
  provide : (arguments : Bindings) → (start : Nat) →
    Option (Implementation timing gadgets globals fields extra gadget arguments start)

def Provider.family {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    (provider : Provider timing gadgets globals fields extra) :
    QuantifiedCallSynthesis.Family timing gadgets globals fields extra where
  name := provider.gadget.name
  prove locals active offset args time request child := by
    rcases request with ⟨gadget, fresh, found, closed, spanClosed⟩
    have same := Option.some.inj (provider.found.symm.trans found)
    subst gadget
    let begin := SourceCompletion.start globals locals offset time
    let arguments := SourceCompletion.arguments globals locals provider.gadget args
    match provider.provide arguments begin with
    | none => exact none
    | some implementation =>
        let proof := implementation.block.reuseLocal child implementation.proof
        match named : GadgetServiceSpec.readProfile fields provider.gadget.name with
        | none => exact none
        | some profile =>
            if admitted : ReservationAdmission.parentFits child.groups
                ⟨begin, begin + SourceCompletion.span globals locals provider.gadget args,
                  profile⟩ = true then
              exact some ⟨proof, profile, named, admitted⟩
            else exact none

#verify_clean Provider.family
end FormalRV.QParamSpecSys.ResolvedCallFamily
