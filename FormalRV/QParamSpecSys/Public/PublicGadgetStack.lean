import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.SourceAssembly.SourceStackExtension

/-! Reuse an opaque public contract under additional enclosing callers. Only
call-stack freshness changes. The complete execution, service and ownership
proofs remain the saved values, with no instruction expansion or event sorting. -/
namespace FormalRV.QParamSpecSys.PublicGadgetStack
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {name : String} {args : List IdxExpr}
  {time : Time} {gadget : SysGadget}

def child (suffix : List String)
    (apart : ∀ member ∈ gadgets, suffix.contains member.name = false)
    (saved : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) :
    Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: (active ++ suffix))
      (SourceCompletion.start globals locals offset time) gadget.body where
  groups := saved.groups
  actions := saved.actions
  layout := by
    simpa only [List.cons_append] using SourceStackExtension.layout suffix apart saved.layout
  registry := saved.registry

def certificate {publicSpecs : List (String × GadgetInterfaceSpec.Declaration)}
    (suffix : List String) (apart : ∀ member ∈ gadgets, suffix.contains member.name = false)
    {saved : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body}
    (contract : PublicGadgetContract.Certificate publicSpecs saved) :
    PublicGadgetContract.Certificate publicSpecs (child suffix apart saved) where
  authored := contract.authored
  named := contract.named
  resources := {
    proof := contract.resources.proof
    profile := contract.resources.profile
    named := contract.resources.named
    admitted := contract.resources.admitted }
  memory := contract.memory
  routing := contract.routing
  protocol := contract.protocol

theorem operations (suffix : List String)
    (apart : ∀ member ∈ gadgets, suffix.contains member.name = false)
    (saved : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) :
    (child suffix apart saved).groups.flatMap GadgetServices.CertifiedGroup.ops =
      saved.groups.flatMap GadgetServices.CertifiedGroup.ops := rfl

#verify_clean child
#verify_clean certificate
#verify_clean operations
end FormalRV.QParamSpecSys.PublicGadgetStack
