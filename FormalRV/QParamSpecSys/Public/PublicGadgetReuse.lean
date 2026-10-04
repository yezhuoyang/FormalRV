import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.CallContracts.SourceFieldExtension
import FormalRV.QParamSpecSys.Commands.GadgetTableExtension

/-! Reuse a complete public gadget proof in a larger caller context. Only name resolution,
named budgets, return counts, service profiles and the authored interface must agree.
The existing source assembler transports the layout; execution, physical memory, routing
and record proofs are carried by reference. No resource checker or event sorter is rerun.
-/
namespace FormalRV.QParamSpecSys.PublicGadgetReuse
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

variable {timing : SysParams} {before after : List SysGadget} {globals : Bindings}
  {oldFields newFields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {locals : Bindings} {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}

noncomputable def child (table : GadgetTableExtension.Preserves before after)
    (fields : SourceFieldExtension.Compatible before oldFields newFields)
    (saved : Block timing before globals oldFields extra locals active offset gadget.body) :
    Block timing after globals newFields extra locals active offset gadget.body :=
  GadgetTableExtension.block table (SourceFieldExtension.block fields saved)

noncomputable def certificate
    (table : GadgetTableExtension.Preserves before after)
    (fields : SourceFieldExtension.Compatible before oldFields newFields)
    (found : before.find? (fun g ↦ g.name == name) = some gadget)
    {oldPublic newPublic : List (String × GadgetInterfaceSpec.Declaration)}
    (interfaces : newPublic.find? (fun item ↦ item.1 == name) =
      oldPublic.find? (fun item ↦ item.1 == name))
    {source : Block timing before globals oldFields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body}
    (saved : PublicGadgetContract.Certificate oldPublic source) :
    PublicGadgetContract.Certificate newPublic (child table fields source) where
  authored := saved.authored
  named := interfaces.trans saved.named
  resources := {
    proof := saved.resources.proof.withFields newFields
      ((fields name gadget found).1.trans saved.resources.proof.storage.named)
      ((fields name gadget found).2.1.trans saved.resources.proof.storage.namedReturn)
    profile := saved.resources.profile
    named := (fields name gadget found).2.2.trans saved.resources.named
    admitted := saved.resources.admitted }
  memory := saved.memory
  routing := saved.routing
  protocol := saved.protocol

#verify_clean child
#verify_clean certificate
end FormalRV.QParamSpecSys.PublicGadgetReuse
