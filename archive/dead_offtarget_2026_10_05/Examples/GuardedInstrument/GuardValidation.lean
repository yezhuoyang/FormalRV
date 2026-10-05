import FormalRV.Compile.System.Physical.SystemGuardValidation
import FormalRV.Examples.GuardedInstrument.GuardRead
import FormalRV.Examples.GuardedInstrument.BranchResources
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess
import FormalRV.Compile.System.Physical.SystemDecode
import FormalRV.Examples.GuardedInstrument.GuardValidationInput

/-! Actual OCaml R2 helper output with an empty and a nonempty parity group. Source linking
rejects removing the empty group even though that mutation passes independent resource admission.
The unconditional selector still costs 500 ns and transfers one already-decoded bit. -/
namespace FormalRV.Examples.GuardedInstrument.GuardValidation

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def source from "FormalRV/Examples/GuardedInstrument/guard_read_empty_group.sysprog"
sys_contract_fields sourceMachine "machine" from
  "FormalRV/Examples/GuardedInstrument/guard_read_empty_group.sysprog"
sys_contract_fields sourceSpec "spec" from
  "FormalRV/Examples/GuardedInstrument/guard_read_empty_group.sysprog"

def selectors : List SystemSelectors.Selector := match GuardValidationInput.source with
  | .guard selectors _ => selectors
  | _ => []

def qecChild : FormalRV.QParamQEC.Syntax.Stmt := match GuardValidationInput.source with
  | .guard _ (.stmt instruction) => instruction
  | _ => .release

def boundary : SysProg := match source.body with
  | .seq _ (.seq _ (.seq _ rest)) => rest
  | _ => .skip

def groups : List RecordBand := [⟨.lit 1, .lit 0, .c⟩, ⟨.lit 0, .lit 0, .c⟩]
def child : SysProg := .op (GuardRead.Taken.ops.get ⟨4, by decide +kernel⟩)

theorem boundary_shape : boundary =
    .seq (.op GuardRead.selector) (.guard groups child) := by decide +kernel

theorem source_linked : SystemGuardValidation.check source.env none selectors boundary = true := by
  decide +kernel

theorem original_groups : SystemSelectors.expectedGroups source.env none selectors =
    some [[], [(.c, 0)]] := by decide +kernel

theorem original_qec_shape : GuardValidationInput.source = .guard selectors (.stmt qecChild) := rfl

theorem child_source_linked : SystemDecode.checkStatement GuardRead.arena source.env qecChild
    (GuardRead.Taken.ops.get ⟨4, by decide +kernel⟩) = true := by decide +kernel

/-- The unreachable child is nevertheless validated independently against the exported QEC. -/
theorem child_execution (offset : Nat) (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    SystemPhysicalInstrument.leaf GuardRead.arena source.env offset
      (GuardRead.Taken.ops.get ⟨4, by decide +kernel⟩) state = .ok [state] :=
  SystemDecode.checked_execution GuardRead.arena source.env (.lit 1) .cRec
    ⟨.lit 1, .lit 2⟩ (GuardRead.Taken.ops.get ⟨4, by decide +kernel⟩)
    child_source_linked offset state

theorem dropping_empty_group_refused :
    SystemGuardValidation.check source.env none selectors
      (.seq (.op GuardRead.selector) (.guard [⟨.lit 0, .lit 0, .c⟩] child)) = false := by
  decide +kernel

theorem dropping_transfer_refused :
    SystemGuardValidation.check source.env none selectors
      (.seq (.op { GuardRead.selector with reads := [] }) (.guard groups child)) = false := by
  decide +kernel

theorem hidden_effects_refused :
    ([{ GuardRead.selector with writes := [⟨.lit 1, .lit 1, .c⟩] },
      { GuardRead.selector with qubits := [⟨.data, .lit 0, none, none⟩] },
      { GuardRead.selector with adaptive := true },
      { GuardRead.selector with kind := .decodeSyndrome (.lit 1) }].all fun op ↦
        !(SystemGuardValidation.check source.env none selectors
          (.seq (.op op) (.guard groups child)))) = true := by
  decide +kernel

theorem exact_source_transfer : Protocol.recordKeys source.env GuardRead.selector.reads =
    [(.c, 0)] := by
  have linked := source_linked
  rw [boundary_shape] at linked
  exact SystemGuardValidation.source_reads source.env none selectors GuardRead.selector groups
    child [[], [(.c, 0)]] linked original_groups

theorem boundary_execution (calls : Calls (Matrix (Fin 4) (Fin 4) ℂ)) (offset : Nat)
    (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    run (SystemPhysicalInstrument.leaf GuardRead.arena) calls source.env offset boundary state =
      .ok [state] := by
  have linked := source_linked
  rw [boundary_shape] at linked ⊢
  rw [SystemGuardValidation.checked_execution GuardRead.arena source.env none selectors
    GuardRead.selector groups child [[], [(.c, 0)]] (by decide +kernel) linked original_groups]
  rfl

/-- The complete parsed program retains all four measurement outcomes, including zero weights. -/
theorem execution_equal (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    execute (SystemPhysicalInstrument.leaf GuardRead.arena) source.gadgets [] 0
      source.env 0 source.body state =
    execute (SystemPhysicalInstrument.leaf GuardRead.arena) GuardRead.Skipped.program.gadgets [] 0
      GuardRead.Skipped.program.env 0 GuardRead.Skipped.program.body state := by
  rfl

theorem payload_sensitive (latency capacity : Nat) (positive : 0 < latency) :
    MachineContract.weight { GuardRead.Skipped.timing with frameUpdateNs := latency }
      source.env .classical GuardRead.selector ≤ capacity ↔ 1000 ≤ capacity * latency := by
  exact SystemGuardValidation.service_bandwidth
    { GuardRead.Skipped.timing with frameUpdateNs := latency } source.env groups GuardRead.selector
    (by decide +kernel) capacity positive

theorem decoded_even_when_false (before after : Protocol.State)
    (executed : Protocol.step GuardRead.Skipped.timing source.env before GuardRead.selector =
      some after) :
    ∃ record ∈ before.records, record.key = (.c, 0) ∧ record.readyAt ≤ 4000 ∧
      ∃ doneAt, record.decodedAt = some doneAt ∧ doneAt ≤ 4000 := by
  exact SystemGuardValidation.service_decoded GuardRead.Skipped.timing source.env groups
    GuardRead.selector (by decide +kernel) before after executed (.c, 0) (by decide +kernel)

theorem scheduled_linked : SystemGuardValidation.scheduledCheck GuardRead.Skipped.timing
    source.env 0 none selectors boundary = true := by decide +kernel

theorem selector_latency_refused : SystemGuardValidation.scheduledCheck
    { GuardRead.Skipped.timing with frameUpdateNs := 501 }
    source.env 0 none selectors boundary = false := by decide +kernel

theorem zero_latency_refused : SystemGuardValidation.scheduledCheck
    { GuardRead.Skipped.timing with frameUpdateNs := 0 }
    source.env 0 none selectors boundary = false := by decide +kernel

theorem early_opaque_child_refused : SystemGuardValidation.scheduledCheck GuardRead.Skipped.timing
    source.env 0 none selectors (.seq (.op GuardRead.selector)
      (.guard groups (.call "opaque" [] ⟨.lit 4499, .ns⟩))) = false := by decide +kernel

theorem authored_machine_and_budget :
    AuthoredResourceSpec.machineBinds sourceMachine source
      GuardRead.Taken.timing GuardRead.Taken.supply = true ∧
    AuthoredResourceSpec.readBudget sourceSpec = some ⟨2, 6500⟩ := by decide +kernel

/-- Reuse both existing local path certificates, with exact operations and all machine axes. -/
theorem source_resources (events : List SystemInstrumentTrace.Event)
    (allowed : SystemInstrumentPaths.paths BranchResources.noCalls source.env 0
      source.body events) :
    ∃ ops, SystemInstrumentPaths.Reifies events ops ∧
      ∃ certificate : VerifiedResources.Certificate GuardRead.Taken.timing source.env
        GuardRead.Taken.supply [] 2 (Materialize.asProgram ops),
        certificate.ledger.peak ≤ 2 ∧
          TextResourceAudit.completionNs GuardRead.Taken.timing source.env ops ≤ 6500 := by
  exact BranchResources.source_path_program_spec events allowed

theorem physical_success : SystemInstrumentSequence.Succeeds
    (execute (SystemPhysicalInstrument.leaf GuardRead.arena) [] [] 0 source.env 0 source.body) := by
  apply SystemInstrumentSuccess.execute_checked _ [] [] 0
    (fun env _ op ↦ (SystemPhysicalInstrument.read env GuardRead.arena op).isSome)
    (fun _ _ _ ↦ false)
  · exact SystemPhysicalSuccess.leaf_succeeds GuardRead.arena
  · intro _ _ _ impossible
    cases impossible
  · decide +kernel

/-- Successful physical execution, exact source traces, every machine limit and the printed
program budget. Local certificates are reused instead of checking the caller again. -/
theorem complete_program_spec (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    AuthoredResourceSpec.machineBinds sourceMachine source
      GuardRead.Taken.timing GuardRead.Taken.supply = true ∧
    AuthoredResourceSpec.readBudget sourceSpec = some ⟨2, 6500⟩ ∧
    SystemGuardValidation.scheduledCheck GuardRead.Taken.timing source.env 0
      none selectors boundary = true ∧
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List SystemInstrumentTrace.Event)),
      execute (SystemInstrumentTrace.leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
        [] [] 0 source.env 0 source.body (SystemInstrumentTrace.attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, SystemInstrumentPaths.Reifies next.quantum.2 ops ∧
        ∃ certificate : VerifiedResources.Certificate GuardRead.Taken.timing source.env
          GuardRead.Taken.supply [] 2 (Materialize.asProgram ops),
          certificate.ledger.peak ≤ 2 ∧
            TextResourceAudit.completionNs GuardRead.Taken.timing source.env ops ≤ 6500 := by
  obtain ⟨physical, success⟩ := physical_success state
  obtain ⟨outputs, traced, _⟩ := SystemInstrumentTrace.execution_success
    (SystemPhysicalInstrument.leaf GuardRead.arena) [] [] 0 source.env 0 source.body
    (SystemInstrumentTrace.attach [] state) physical success
  refine ⟨authored_machine_and_budget.1, authored_machine_and_budget.2,
    scheduled_linked, outputs, traced, ?_⟩
  intro next member
  exact source_resources _ (SystemInstrumentPaths.actual_path
    (SystemPhysicalInstrument.leaf GuardRead.arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) BranchResources.noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    source.env 0 source.body state outputs traced next member)

#verify_clean boundary_shape
#verify_clean source_linked
#verify_clean original_groups
#verify_clean original_qec_shape
#verify_clean child_source_linked
#verify_clean child_execution
#verify_clean dropping_empty_group_refused
#verify_clean dropping_transfer_refused
#verify_clean hidden_effects_refused
#verify_clean exact_source_transfer
#verify_clean boundary_execution
#verify_clean execution_equal
#verify_clean payload_sensitive
#verify_clean decoded_even_when_false
#verify_clean scheduled_linked
#verify_clean selector_latency_refused
#verify_clean zero_latency_refused
#verify_clean early_opaque_child_refused
#verify_clean authored_machine_and_budget
#verify_clean source_resources
#verify_clean physical_success
#verify_clean complete_program_spec

end FormalRV.Examples.GuardedInstrument.GuardValidation
