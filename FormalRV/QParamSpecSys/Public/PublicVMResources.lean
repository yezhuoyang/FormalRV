import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.Commands.VMResources

/-! Public-interface coverage is additional to, and never a replacement for, the canonical
whole-program resource certificate. Each reachable call has a source-bound public contract;
loops use a quantified body proof, not an unrolled proof list. -/
namespace FormalRV.QParamSpecSys.PublicVMResources
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open GadgetInterfaceSpec
set_option autoImplicit false

inductive Coverage (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat)
    (publicSpecs : List (String × Declaration)) :
    Bindings → List String → Nat → SysProg → Prop
  | skip {locals active offset} : Coverage timing gadgets globals fields extra publicSpecs
      locals active offset .skip
  | op {locals active offset op} : Coverage timing gadgets globals fields extra publicSpecs
      locals active offset (.op op)
  | seq {locals active offset a b}
      (first : Coverage timing gadgets globals fields extra publicSpecs locals active offset a)
      (second : Coverage timing gadgets globals fields extra publicSpecs locals active offset b) :
      Coverage timing gadgets globals fields extra publicSpecs locals active offset (.seq a b)
  | guard {locals active offset records body}
      (bodyProof : Coverage timing gadgets globals fields extra publicSpecs locals active offset body) :
      Coverage timing gadgets globals fields extra publicSpecs locals active offset (.guard records body)
  | loop {locals active offset binder lo hi period body}
      (trips : ∀ j, j < hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) →
        Coverage timing gadgets globals fields extra publicSpecs
          ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) active
          (offset + j * period.toNs (envOf (locals ++ globals))) body) :
      Coverage timing gadgets globals fields extra publicSpecs locals active offset
        (.forRange binder lo hi period body)
  | call {locals active offset name args time gadget}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (child : SourceServices.Block timing gadgets globals fields extra
        (SourceCompletion.arguments globals locals gadget args) (name :: active)
        (SourceCompletion.start globals locals offset time) gadget.body)
      (certificate : PublicGadgetContract.Certificate publicSpecs child)
      (nested : Coverage timing gadgets globals fields extra publicSpecs
        (SourceCompletion.arguments globals locals gadget args) (name :: active)
        (SourceCompletion.start globals locals offset time) gadget.body) :
      Coverage timing gadgets globals fields extra publicSpecs locals active offset (.call name args time)

structure Certificate (machineFields specFields : List (String × Nat))
    (publicSpecs : List (String × Declaration)) (file : FormalRV.QParamSys.Parser.SysFile) where
  resources : VMResources.Certificate machineFields specFields file
  declared : ∀ gadget ∈ file.gadgets, ∃ declaration,
    publicSpecs.find? (fun item ↦ item.1 == gadget.name) = some (gadget.name, declaration)
  publicCalls : Coverage resources.physical.timing file.gadgets file.witness specFields
    (VerifiedResources.factoryDemand resources.physical.factories) publicSpecs [] [] 0 file.body
  routing : PublicRoutingContract.Admitted resources.physical.timing file.env
    resources.source.services.block.actions
  lower : AuthoredResourceSpec.Budget
  lowerQubits : AuthoredResourceSpec.required specFields "peak_qubits_min" = some lower.qubits
  lowerTime : AuthoredResourceSpec.required specFields "runtime_ns_min" = some lower.runtimeNs
  everySchedule : ∀ {body : SysProg}
    (candidate : VerifiedResources.Certificate resources.physical.timing file.env
      resources.physical.supply resources.physical.factories
      (resources.physical.execution.totals.data.eval file.env) body),
    ProgramResourceBounds.SameInstructions resources.physical.execution.ops candidate.ops →
    lower.qubits ≤ candidate.ledger.peak ∧
      lower.runtimeNs ≤ TextResourceAudit.completionNs resources.physical.timing file.env candidate.ops

theorem Certificate.qubits {machineFields specFields : List (String × Nat)}
    {publicSpecs : List (String × Declaration)} {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : Certificate machineFields specFields publicSpecs file) :
    max certificate.resources.physical.execution.region.ledger.peak
      certificate.resources.source.services.memory.final.peak ≤
        certificate.resources.physical.budget.qubits := certificate.resources.qubits

theorem Certificate.services {machineFields specFields : List (String × Nat)}
    {publicSpecs : List (String × Declaration)} {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : Certificate machineFields specFields publicSpecs file)
    (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load certificate.resources.source.services.block.groups axis time ≤
      MachineContract.capacity certificate.resources.physical.supply axis :=
  certificate.resources.source.reserved_services axis time

#verify_clean Certificate.qubits
#verify_clean Certificate.services
end FormalRV.QParamSpecSys.PublicVMResources
