import FormalRV.Examples.GuardedInstrument.DependencyFloor
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Resource admission for every physical outcome of the retained compiler-helper guard.
The source path theorem supplies the connection to the original guarded AST; each alternative
uses its existing canonical resource certificate, including its exact protocol return. -/
namespace FormalRV.Examples.GuardedInstrument.BranchResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace
open SystemInstrumentPaths GuardRead

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_contract_fields sourceMachine "machine" from
  "FormalRV/Examples/GuardedInstrument/guard_read.sysprog"
sys_contract_fields sourceSpec "spec" from
  "FormalRV/Examples/GuardedInstrument/guard_read.sysprog"

theorem source_declarations :
    AuthoredResourceSpec.machineBinds sourceMachine DependencyFloor.charged
      Taken.timing Taken.supply = true ∧
    AuthoredResourceSpec.readBudget sourceSpec = some ⟨2, 6500⟩ ∧
    DependencyFloor.charged.totals = Taken.program.totals := by decide +kernel

def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def events (ops : List SysOp) : List Event :=
  ops.map (fun op ↦ ⟨Taken.program.env, 0, op⟩)

theorem source_paths (trace : List Event) :
    paths noCalls Taken.program.env 0 DependencyFloor.charged.body trace ↔
      trace = events Skipped.ops ∨ trace = events Taken.ops := by
  rw [DependencyFloor.source_shape]
  simp only [paths, append, DependencyFloor.body]
  constructor
  · rintro ⟨a, b, rfl, ⟨c, d, rfl, ⟨e, f, rfl,
      ⟨g, h, rfl, chosen, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases chosen with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
        ⟨_, [], rfl, Or.inl rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
        ⟨_, _, rfl, Or.inr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem skipped_reifies : Reifies (events Skipped.ops) Skipped.ops := by
  have proof := reifies_map [] 0 Skipped.ops (by decide +kernel)
  exact proof

theorem taken_reifies : Reifies (events Taken.ops) Taken.ops := by
  have proof := reifies_map [] 0 Taken.ops (by decide +kernel)
  exact proof

theorem all_paths_certified : ResourceFamily Taken.timing Taken.program.env Taken.supply [] 2
    (paths noCalls Taken.program.env 0 DependencyFloor.charged.body) := by
  intro trace permitted
  rcases (source_paths trace).mp permitted with rfl | rfl
  · exact ⟨Skipped.ops, skipped_reifies, ⟨Skipped.certificate.execution.region⟩⟩
  · exact ⟨Taken.ops, taken_reifies, ⟨Taken.certificate.execution.region⟩⟩

/-- No equality with a failed execution can discharge this theorem's successful-output premise.
The quantum input is an arbitrary density matrix, not a selected classical basis input. -/
theorem actual_physical_resources
    (state : State (Matrix (Fin 4) (Fin 4) ℂ))
    (outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)))
    (success : execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0
      Taken.program.env 0 DependencyFloor.charged.body (attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
      Nonempty (VerifiedResources.Certificate Taken.timing Taken.program.env Taken.supply [] 2
        (Materialize.asProgram ops)) := by
  apply actual_resources (SystemPhysicalInstrument.leaf arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    Taken.program.env 0 DependencyFloor.charged.body state Taken.timing Taken.supply [] 2
    all_paths_certified outputs success

theorem exact_protocol_returns_differ :
    Protocol.run Taken.timing Taken.program.env Taken.ops (Protocol.initial []) ≠
      Protocol.run Skipped.timing Skipped.program.env Skipped.ops (Protocol.initial []) := by
  decide +kernel

theorem selector_cost_and_floor :
    opHoldNsAt Taken.timing Taken.program.env GuardRead.selector.kind = 500 ∧
    SystemScheduleFloor.check 4500 Taken.program.env 0 DependencyFloor.body = true := by
  decide +kernel

theorem physical_action_succeeds (action : SystemPhysicalInstrument.Action 0)
    (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs, action.step state = .ok outputs := by
  cases action <;> exact ⟨_, rfl⟩

theorem supported_leaf_succeeds (op : SysOp)
    (supported : (SystemPhysicalInstrument.read Taken.program.env arena op).isSome = true)
    (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs, SystemPhysicalInstrument.leaf arena Taken.program.env 0 op state = .ok outputs := by
  cases found : SystemPhysicalInstrument.read Taken.program.env arena op with
  | none => simp [found] at supported
  | some action =>
      simpa only [SystemPhysicalInstrument.leaf, found] using physical_action_succeeds action state

theorem supported_leaf_contract (op : SysOp)
    (supported : (SystemPhysicalInstrument.read Taken.program.env arena op).isSome = true) :
    SystemInstrumentConservation.Conserves (fun _ ↦ True) (fun _ ↦ (0 : Nat))
      (SystemPhysicalInstrument.leaf arena Taken.program.env 0 op) := by
  intro state _
  obtain ⟨outputs, success⟩ := supported_leaf_succeeds op supported state
  exact ⟨outputs, success, by simp, by simp⟩

/-- Discharges success for every input matrix and record state; no chosen branch is assumed. -/
theorem physical_execution_succeeds (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs, execute (SystemPhysicalInstrument.leaf arena) [] [] 0 Taken.program.env 0
      DependencyFloor.charged.body state = .ok outputs := by
  have contracts : SystemInstrumentConservation.Requirements (fun _ ↦ True)
      (fun _ ↦ (0 : Nat)) (SystemPhysicalInstrument.leaf arena)
      (fun name _ _ _ ↦ .error (.callFuel name)) Taken.program.env 0
      DependencyFloor.charged.body := by
    rw [DependencyFloor.source_shape]
    refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    all_goals exact supported_leaf_contract _ (by decide +kernel)
  obtain ⟨outputs, success, _⟩ := SystemInstrumentConservation.run_conserves_scoped
    (fun _ ↦ True) (fun _ ↦ (0 : Nat)) _ _ Taken.program.env 0
    DependencyFloor.charged.body contracts state trivial
  exact ⟨outputs, success⟩

theorem complete_physical_branch_certificate (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0 Taken.program.env 0
        DependencyFloor.charged.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        Nonempty (VerifiedResources.Certificate Taken.timing Taken.program.env Taken.supply [] 2
          (Materialize.asProgram ops)) := by
  obtain ⟨physical, success⟩ := physical_execution_succeeds state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf arena)
    [] [] 0 Taken.program.env 0 DependencyFloor.charged.body (attach [] state) physical success
  exact ⟨outputs, traced, actual_physical_resources state outputs traced⟩

/-- The printed whole-program bound is checked for each complete path, as well as the machine.
This is an upper bound for this concrete schedule, not a schedule-independent lower bound. -/
theorem source_path_program_spec (trace : List Event)
    (permitted : paths noCalls Taken.program.env 0 DependencyFloor.charged.body trace) :
    ∃ ops, Reifies trace ops ∧ ∃ certificate : VerifiedResources.Certificate
      Taken.timing Taken.program.env Taken.supply [] 2 (Materialize.asProgram ops),
      certificate.ledger.peak ≤ 2 ∧
        TextResourceAudit.completionNs Taken.timing Taken.program.env ops ≤ 6500 := by
  rcases (source_paths trace).mp permitted with rfl | rfl
  · exact ⟨Skipped.ops, skipped_reifies, Skipped.certificate.execution.region,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨Taken.ops, taken_reifies, Taken.certificate.execution.region,
      by decide +kernel, by decide +kernel⟩

theorem complete_guarded_program_spec (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    AuthoredResourceSpec.machineBinds sourceMachine DependencyFloor.charged
      Taken.timing Taken.supply = true ∧
    AuthoredResourceSpec.readBudget sourceSpec = some ⟨2, 6500⟩ ∧
    DependencyFloor.charged.totals = Taken.program.totals ∧
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0 Taken.program.env 0
        DependencyFloor.charged.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ certificate : VerifiedResources.Certificate Taken.timing Taken.program.env
          Taken.supply [] 2 (Materialize.asProgram ops),
          certificate.ledger.peak ≤ 2 ∧
            TextResourceAudit.completionNs Taken.timing Taken.program.env ops ≤ 6500 := by
  obtain ⟨outputs, success, _⟩ := complete_physical_branch_certificate state
  refine ⟨source_declarations.1, source_declarations.2.1, source_declarations.2.2,
    outputs, success, ?_⟩
  intro next member
  exact source_path_program_spec _ (actual_path (SystemPhysicalInstrument.leaf arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    Taken.program.env 0 DependencyFloor.charged.body state outputs success next member)

/-- The existing nested wrapper contract supplies path evidence at every start and argument.
Neither the pulse implementation nor its matrix proof is reopened at this caller boundary. -/
theorem opaque_wrapper_path (q start : Nat) (bound : q < 2) :
    Produces (fun trace ↦ trace = [TraceContracts.pulseEvent q (start + 50)])
      (SystemInstrumentConservation.dispatch (leaf Quantum.leaf) calling.gadgets [("g", 2)]
        2 "wrapper" [q] start) := by
  apply summary_produces (TraceContracts.pulseSummary q (start + 50))
    (TraceContracts.wrapper_exported q start bound)
  intro state next member
  simp only [TraceContracts.pulseSummary, List.mem_singleton] at member
  subst next
  rfl

#verify_clean source_declarations
#verify_clean source_paths
#verify_clean skipped_reifies
#verify_clean taken_reifies
#verify_clean all_paths_certified
#verify_clean actual_physical_resources
#verify_clean exact_protocol_returns_differ
#verify_clean selector_cost_and_floor
#verify_clean physical_action_succeeds
#verify_clean supported_leaf_succeeds
#verify_clean supported_leaf_contract
#verify_clean physical_execution_succeeds
#verify_clean complete_physical_branch_certificate
#verify_clean source_path_program_spec
#verify_clean complete_guarded_program_spec
#verify_clean opaque_wrapper_path
end FormalRV.Examples.GuardedInstrument.BranchResources
