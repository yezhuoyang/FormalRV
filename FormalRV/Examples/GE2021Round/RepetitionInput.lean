import FormalRV.Examples.GE2021Round.Input

/-! Textual machine and parametric upper/lower specifications for the repeated extraction
fixture. This module does not materialize the loop or assert a source expansion equation. -/
namespace FormalRV.Examples.GE2021Round.RepetitionInput
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_contract_text source_text from "FormalRV/Examples/GE2021Round/repetition.sysprog"
#sys_roundtrip "FormalRV/Examples/GE2021Round/repetition.sysprog"
sys_def_shared caller from "FormalRV/Examples/GE2021Round/repetition.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/GE2021Round/repetition.sysprog"
sys_resource_expressions expressions from "FormalRV/Examples/GE2021Round/repetition.sysprog"

def fields (n : Nat) := ParametricResourceSpec.evaluate
  (fun name ↦ if name == "n" then n else 0) expressions

theorem machine_bound : AuthoredResourceSpec.machineBinds machineFields caller
    Resource.timing Resource.supply = true := by decide +kernel

theorem fixed_machine : machineFields = Resource.machineFields := rfl

theorem written_bounds (n : Nat) :
    AuthoredResourceSpec.required (fields n) "peak_qubits_max" = some 1358 ∧
    AuthoredResourceSpec.required (fields n) "runtime_ns_max" =
      some (353800 * n + (728000 * n + 191) / 192 + 12000) ∧
    AuthoredResourceSpec.required (fields n) "peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required (fields n) "runtime_ns_min" = some (351000 * n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem loop_preserved : ∃ binder lo hi period body tail,
    caller.body = .seq (.forRange binder lo hi period body) tail := by
  exact ⟨_, _, _, _, _, _, rfl⟩

def extraction := (caller.gadgets.find? (fun gadget ↦ gadget.name == "surfaceRound")).get (by rfl)
def original := (Resource.program.gadgets.find? (fun gadget ↦ gadget.name == "surfaceRound")).get (by rfl)

theorem unchanged_extraction : extraction = original := rfl

#verify_clean machine_bound
#verify_clean fixed_machine
#verify_clean written_bounds
#verify_clean loop_preserved
#verify_clean unchanged_extraction
end FormalRV.Examples.GE2021Round.RepetitionInput
