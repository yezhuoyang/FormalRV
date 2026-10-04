import FormalRV.Examples.GuardedInstrument.NestedServices
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Quantified physical resource and SSA certificates for the parsed nested guarded program.
The actual source executor supplies each path; local state/service contracts construct admission.
This file does not assert upstream QEC correctness or replace opaque source-call admission. -/
namespace FormalRV.Examples.GuardedInstrument.NestedResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
open NestedState
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def currentSource from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"
sys_contract_fields specFields "spec" from
  "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"

theorem current_source : currentSource = PotentialSSA.source := rfl

def supply : MachineContract.Supply := {
  qubits := 1, factories := 1, gates := 1, decoders := 1,
  classicalBitsPerUs := 4, routedQubitsPerUs := 4, ancillaQubitsPerUs := 2 }

theorem authored_specs :
    AuthoredResourceSpec.machineBinds machineFields currentSource timing supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨1, 12000⟩ ∧
    DeclaredLowerBounds.readLower specFields = some ⟨1, 6000⟩ ∧
    AuthoredResourceSpec.readBudget specFields "sense_" = some ⟨1, 2000⟩ ∧
    AuthoredResourceSpec.readBudget specFields "batch_" = some ⟨1, 4000⟩ := by decide +kernel

theorem profile_fits (axis : MachineContract.Axis) :
    NestedServices.profile.capacity axis ≤ MachineContract.capacity supply axis := by
  cases axis <;> decide +kernel

theorem authored_gadgets :
    GadgetServiceSpec.readProfile specFields "sense" = some NestedServices.profile ∧
    GadgetServiceSpec.readProfile specFields "batch" = some NestedServices.profile ∧
    AuthoredResourceSpec.required specFields "sense_peak_qubits_min" = some 1 ∧
    AuthoredResourceSpec.required specFields "sense_runtime_ns_min" = some 1000 ∧
    AuthoredResourceSpec.required specFields "batch_peak_qubits_min" = some 1 ∧
    AuthoredResourceSpec.required specFields "batch_runtime_ns_min" = some 2000 ∧
    currentSource.gadgets.map (fun gadget ↦ (gadget.name, gadget.span.toNs env)) =
      [("sense", 2000), ("batch", 4000)] := by decide +kernel

/-- The reusable child proof also inhabits the canonical authored service-contract type. -/
def authored_sense_group (n base time : Nat) (chosen : Bool) :
    GadgetServiceSpec.AuthoredGroup timing env (VerifiedResources.factoryDemand []) specFields
      "sense" time (time + 2000) (ops base time chosen) where
  group := (NestedServices.service n base time chosen).group
  named := authored_gadgets.1
  startBound := rfl
  finishBound := rfl
  exactOps := rfl

/-- A nested caller exports the same authored profile for every path, without replaying children. -/
theorem authored_batch_group (n base time : Nat) (events : List Event)
    (permitted : batchLanguage n base time events) :
    ∃ ops, Reifies events ops ∧
      Nonempty (GadgetServiceSpec.AuthoredGroup timing env (VerifiedResources.factoryDemand [])
        specFields "batch" time (time + 4000) ops) ∧ NestedServices.Facts 2 ops := by
  obtain ⟨service, facts⟩ := NestedServices.batch_service n base time events permitted
  exact ⟨service.ops, service.reifies,
    ⟨⟨service.group, authored_gadgets.2.1, rfl, rfl, rfl⟩⟩, facts⟩

theorem certified_path (n : Nat) (events : List Event) (permitted : programLanguage n events) :
    ∃ ops, Reifies events ops ∧
      ∃ certificate : VerifiedResources.Certificate timing env supply [] 1
        (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
          TextResourceAudit.completionNs timing env ops ≤ 4000 * n ∧
          NestedServices.Facts (2 * n) ops := by
  obtain ⟨state, returned⟩ := program_contract n _ _ initially_ready events permitted
  obtain ⟨service, facts⟩ := NestedServices.program_service n events permitted
  obtain ⟨closed, complete⟩ := ready_closed _ _ _ _ returned
  refine ⟨state.ops, state.reifies,
    GuardedServiceAssembly.certify (dataWidth := 1) (bound := 1) (supply := supply)
      state service closed complete (by decide +kernel) profile_fits,
    state.execution.peakBound, ?_, ?_⟩
  · simpa only [NestedServices.window, Nat.zero_add] using
      GuardedServiceAssembly.same_completion state service
  · rw [SystemPathReification.unique state.reifies service.reifies]
    exact facts

/-- The lower bound changes with the candidate machine's decoder count and classical bandwidth.
It ranges over independently admitted retimings and reorderings, not the concrete printed time. -/
theorem every_schedule_lower_bound (n : Nat) (events : List Event)
    (permitted : programLanguage n events) (ops : List SysOp) (reified : Reifies events ops)
    {machine : MachineContract.Supply} {program : SysProg}
    (candidate : VerifiedResources.Certificate timing env machine [] 1 program)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) (finish : Nat)
    (ends : TextResourceAudit.completionNs timing env candidate.ops ≤ finish) :
    1 ≤ candidate.ledger.peak ∧ 2000 * n ≤ machine.decoders * finish ∧
      6000 * n ≤ machine.classicalBitsPerUs * finish := by
  obtain ⟨service, facts⟩ := NestedServices.program_service n events permitted
  have equal := SystemPathReification.unique reified service.reifies
  have windows := (TextResourceAudit.completion_le_iff _ _ _ _).mp ends
  have decoded := ProgramResourceBounds.every_schedule_work_floor ops candidate same
    .decoders finish windows
  have classical := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish windows
  rw [equal, facts.2] at decoded
  rw [equal, facts.1] at classical
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_, ?_⟩
  · change 1000 * (2 * n) ≤ machine.decoders * finish at decoded
    omega
  · change 3 * (2 * n) * 1000 ≤ machine.classicalBitsPerUs * finish at classical
    omega

/-- The event language is obtained from the actual nested dispatch, for any primitive semantics. -/
theorem source_produces {α : Type*} (original : Leaf α) (n : Nat) :
    Produces (programLanguage n)
      (execute (leaf original) PotentialSSA.source.gadgets [("n", n)] 2
        (PotentialSSA.scope n) 0 PotentialSSA.source.body) := by
  change Produces (programLanguage n) (runIndices (fun i ↦ runIndices (fun j ↦
    run (leaf original) (fun name _ _ _ ↦ .error (.callFuel name))
      (PotentialSSA.localScope n (2 * (0 + i) + (0 + j)))
      ((0 + i * 4000 + 0) + j * 2000 + 0) PotentialSSA.senseBody) (List.range 2))
    (List.range n))
  apply trips_produce
  intro i _
  apply trips_produce
  intro j _
  have dead : ∀ name args start, Produces (noCalls name args start)
      ((fun name _ _ _ ↦ .error (.callFuel name)) name args start : Step (α × List Event)) := by
    intro name args start state outputs impossible
    cases impossible
  simpa only [senseLanguage, Nat.zero_add, Nat.add_zero, Nat.mul_comm] using
    run_produces original _ noCalls dead
      (PotentialSSA.localScope n (2 * i + j)) (4000 * i + 2000 * j) PotentialSSA.senseBody

/-- Successful physical execution, historical SSA, and a canonical physical resource certificate
for every outcome and every loop count. No whole-caller resource run is assumed. -/
theorem complete_physical_resources (n : Nat)
    (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
        PotentialSSA.source.gadgets [("n", n)] 2 (PotentialSSA.scope n) 0
        PotentialSSA.source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        WholeTraceSSA.check env ops = true ∧
        ∃ certificate : VerifiedResources.Certificate timing env supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
          TextResourceAudit.completionNs timing env ops ≤ 4000 * n ∧
          NestedServices.Facts (2 * n) ops := by
  obtain ⟨outputs, traced, ssa⟩ := PotentialSSA.complete_ssa n state
  refine ⟨outputs, traced, ?_⟩
  intro next member
  obtain ⟨delta, permitted, history⟩ :=
    source_produces (SystemPhysicalInstrument.leaf GuardRead.arena) n _ _ traced next member
  have sameHistory : next.quantum.2 = delta := by simpa only [attach, List.nil_append] using history
  have path : programLanguage n next.quantum.2 := sameHistory ▸ permitted
  obtain ⟨ops, image, cert, qubits, time, facts⟩ := certified_path n _ path
  obtain ⟨named, namesImage, _, checked, _, _⟩ := ssa next member
  have sameOps := SystemPathReification.unique image namesImage
  refine ⟨ops, image, ?_, cert, qubits, time, facts⟩
  rw [sameOps]
  have sameEnv : env = PotentialSSA.scope 0 := by
    funext key
    by_cases selected : "n" = key <;> simp [env, PotentialSSA.scope, Materialize.envOf, selected]
  rw [sameEnv]
  exact checked

/-- The numeric lower clause printed for n=3 follows from mandatory decoder work. -/
theorem declared_lower_bound (events : List Event) (permitted : programLanguage 3 events)
    (ops : List SysOp) (reified : Reifies events ops) {program : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply [] 1 program)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    DeclaredLowerBounds.readLower specFields = some ⟨1, 6000⟩ ∧
      1 ≤ candidate.ledger.peak ∧
      6000 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  have lower := every_schedule_lower_bound 3 events permitted ops reified candidate same
    (TextResourceAudit.completionNs timing env candidate.ops) (Nat.le_refl _)
  exact ⟨authored_specs.2.2.1, lower.1, by simpa only [supply, Nat.one_mul] using lower.2.1⟩

/-- Authored upper-budget admission for every actual physical output at the printed witness.
The source is reparsed above, and every machine parameter is checked by machineBinds. -/
theorem declared_upper_bound (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields currentSource timing supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨1, 12000⟩ ∧
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
        currentSource.gadgets [("n", 3)] 2 (PotentialSSA.scope 3) 0 currentSource.body
        (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        WholeTraceSSA.check env ops = true ∧
        ∃ certificate : VerifiedResources.Certificate timing env supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
          TextResourceAudit.completionNs timing env ops ≤ 12000 := by
  obtain ⟨outputs, traced, certified⟩ := complete_physical_resources 3 state
  refine ⟨authored_specs.1, authored_specs.2.1, outputs, ?_, ?_⟩
  · simpa only [current_source] using traced
  · intro next member
    obtain ⟨ops, image, ssa, cert, qubits, time, _⟩ := certified next member
    exact ⟨ops, image, ssa, cert, qubits, time⟩

#verify_clean current_source
#verify_clean authored_specs
#verify_clean profile_fits
#verify_clean authored_gadgets
#verify_clean authored_sense_group
#verify_clean authored_batch_group
#verify_clean certified_path
#verify_clean every_schedule_lower_bound
#verify_clean source_produces
#verify_clean complete_physical_resources
#verify_clean declared_lower_bound
#verify_clean declared_upper_bound
end FormalRV.Examples.GuardedInstrument.NestedResources
