import FormalRV.Examples.CallStorage.Proofs
import FormalRV.QParamSpecSys.CallContracts.SourceServicesFields
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport

/-! Vary a caller's written runtime bound while reusing its saved nested gadget contracts.
The parameter changes only the program allowance; the implementation still finishes at 1100 ns.
-/
namespace FormalRV.Examples.CompactRouting.FieldReuse
open QParamSpecSys FormalRV.System.SysProg CallStorage SourceServicesFields
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def fields (slack : Nat) : List (String × Nat) :=
  nested_return.specFields.map (fun field ↦
    if field.1 == "runtime_ns_max" then (field.1, 1100 + slack) else field)

theorem prepare_agreement (slack : Nat) :
    Agreement nested_return.specFields (fields slack) "prepare" := by
  constructor <;> rfl

theorem outer_agreement (slack : Nat) :
    Agreement nested_return.specFields (fields slack) "outer" := by
  constructor <;> rfl

theorem declared (slack : Nat) :
    DeclaredAgreement nested_return.program.gadgets nested_return.specFields (fields slack) := by
  intro name found
  by_cases prepare : name = "prepare"
  · subst name
    exact prepare_agreement slack
  by_cases outer : name = "outer"
  · subst name
    exact outer_agreement slack
  have missing : (nested_return.program.gadgets.find?
      (fun gadget ↦ gadget.name == name)).isSome = false := by
    have prepareFalse : ("prepare" == name) = false := by simp [Ne.symm prepare]
    have outerFalse : ("outer" == name) = false := by simp [Ne.symm outer]
    simp [nested_return.program, List.find?, prepareFalse, outerFalse]
  rw [missing] at found
  contradiction

theorem entries (slack : Nat) :
    ∀ name ∈ registryNames nested_return.source_services.block.registry,
      Agreement nested_return.specFields (fields slack) name := by
  intro name member
  have names : registryNames nested_return.source_services.block.registry = ["outer"] := rfl
  rw [names, List.mem_singleton] at member
  subst name
  exact outer_agreement slack

def reused (slack : Nat) :=
  SourceServicesFields.certificate nested_return.source_services (declared slack) (entries slack)
    ⟨1, 1100 + slack⟩ rfl nested_return.source_services.memoryBudget

theorem exact_groups (slack : Nat) :
    (reused slack).block.groups = nested_return.source_services.block.groups := rfl

theorem exact_memory (slack : Nat) :
    (reused slack).memory.final = nested_return.source_services.memory.final := rfl

theorem services (slack : Nat) (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load (reused slack).block.groups axis time ≤
      MachineContract.capacity nested_return.supply axis :=
  (reused slack).services_fit axis time

theorem completion (slack : Nat) :
    SourceCompletion.check nested_return.timing nested_return.program.gadgets
      nested_return.program.witness (fields slack) nested_return.source_completion.fuel
      [] [] 0 nested_return.program.body (1100 + slack) = true := by
  rw [SourceServicesFields.completion (declared slack)]
  exact SourceCompletionTransport.deadline_mono nested_return.source_completion.accepted
    (Nat.le_add_right 1100 slack)

/-- Editing the caller allowance cannot hide a changed callee service contract. -/
theorem changed_ancilla_bandwidth_rejected :
    ¬ Agreement nested_return.specFields
      (("prepare_reserved_ancilla_bandwidth", 0) :: nested_return.specFields) "prepare" := by
  intro same
  have : GadgetServiceSpec.readProfile
      (("prepare_reserved_ancilla_bandwidth", 0) :: nested_return.specFields) "prepare" = none :=
    rfl
  have equality := same.profile
  rw [this] at equality
  cases equality

#verify_clean prepare_agreement
#verify_clean outer_agreement
#verify_clean declared
#verify_clean entries
#verify_clean reused
#verify_clean exact_groups
#verify_clean exact_memory
#verify_clean services
#verify_clean completion
#verify_clean changed_ancilla_bandwidth_rejected

end FormalRV.Examples.CompactRouting.FieldReuse
