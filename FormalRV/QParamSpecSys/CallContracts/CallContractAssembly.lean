import FormalRV.QParamSpecSys.CallContracts.CompositeCall
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary
import FormalRV.QParamSpecSys.CallMemory.LocalCallContract

/-! Close source-bound calls with existing local contracts. The constructor checks the parent
service envelope but never runs a callee lifetime or opaque-memory interpreter. Identity
rebinding transports all local obligations before the ordinary caller assembler sees the call.
-/
namespace FormalRV.QParamSpecSys.CallContractAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission IdentityTransport
set_option autoImplicit false

/-- Other program specifications may change while this gadget's named contract stays fixed. -/
def LocalProof.withFields {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List CallMemory.Action}
    (source : LocalProof timing env fields name start finish ops actions)
    (targetFields : List (String × Nat))
    (budget : AuthoredResourceSpec.readBudget targetFields (name ++ "_") =
      some source.storage.budget)
    (returned : CallLifetimeContract.returnCount targetFields name =
      some source.storage.returned) :
    LocalProof timing env targetFields name start finish ops actions where
  storage := {source.storage with named := budget, namedReturn := returned}
  memory := source.memory
  memoryBound := source.memoryBound
  physicalBound := source.physicalBound
  returns := source.returns

/-- Rebinding needs local images only; every return and memory obligation is inherited. -/
def LocalProof.rebind {timing : SysParams} {fromEnv toEnv : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {sources targets : List SysOp} {sourceActions targetActions : List CallMemory.Action}
    (source : LocalProof timing fromEnv fields name start finish sources sourceActions)
    (ρ : Renaming) (ops : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (actions : List.Forall₂ (ActionImage ρ fromEnv toEnv) sourceActions targetActions) :
    LocalProof timing toEnv fields name start finish targets targetActions where
  storage := lifetimeContract ρ fromEnv toEnv ops source.storage
  memory := localMemory ρ fromEnv toEnv ops actions source.memory
  memoryBound := by rw [localMemory_final]; exact source.memoryBound
  physicalBound := by rw [localMemory_final]; exact source.physicalBound
  returns := by
    simpa only [localMemory_final, lifetimeContract, frameState, IdentityTransport.memory,
      List.map_map, Function.comp_def, lease] using source.returns.map ρ.qubit

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {locals : Bindings} {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}

/-- Bind local proofs to the actual call arguments, body and full parent reservation. -/
def closeBody
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (proof : LocalProof timing (envOf globals) fields name
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args)
      (child.groups.flatMap CertifiedGroup.ops) child.actions) :
    Option (Block timing gadgets globals fields extra locals active offset
      (.call name args time)) := do
  if !(exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
      gadget.span.value) then none else
    match named : GadgetServiceSpec.readProfile fields name with
    | none => none
    | some profile =>
      let start := SourceCompletion.start globals locals offset time
      let parent : Reservation :=
        ⟨start, start + SourceCompletion.span globals locals gadget args, profile⟩
      if admitted : parentFits child.groups parent then
        return ⟨[composed child.groups parent admitted],
          [.call (memorySummary proof.storage proof.memory)],
          .call (group := composed child.groups parent admitted)
            fresh found closed child.layout named rfl rfl rfl admitted
            proof.storage proof.memory proof.memoryBound proof.physicalBound proof.returns,
          .cons (.call (composed child.groups parent admitted) name child.actions
            proof.storage proof.memory proof.physicalBound) .nil⟩
      else none

/-- Successful reconstruction is indexed by the actual caller, including locals and call stack. -/
theorem source_exact
    (block :
      Block timing gadgets globals fields extra locals active offset (.call name args time)) :
    Expands gadgets globals locals active offset (.call name args time)
      (block.groups.flatMap CertifiedGroup.ops) := block.layout.expands

#verify_clean LocalProof.rebind
#verify_clean LocalProof.withFields
#verify_clean closeBody
#verify_clean source_exact
end FormalRV.QParamSpecSys.CallContractAssembly
