import FormalRV.Examples.GE2021PreparationShared.RelocatedOperations
import FormalRV.QParamSpecSys.Public.PublicProtocolNormalization

/-! Source-linked resource bounds for the actual readable parametric preparation.
All machine axes, lifetimes, SSA and public record effects come from saved local
proofs. The lower bound quantifies over independently admitted schedules, including
retiming and reordering. This is one returning preparation, not full GE2021. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedResources
open FormalRV.System.SysProg QParamSpecSys Materialize
open EncoderInput (env)
open RelocatedOperations (atEpoch normalized_epoch)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

noncomputable def ledger (abase sbase epoch : Nat) :=
  (RetainedRelocation.proof abase sbase epoch).storage.ledger

theorem lifetime (abase sbase epoch : Nat) :
    Lifetimes.run Input.timing env (atEpoch abase sbase epoch) (Lifetimes.initial []) =
      some (ledger abase sbase epoch) := by
  have moved := IdentityTransport.memory_run OperandNormalization.identity Input.timing
    (OperandNormalization.images env (atEpoch abase sbase epoch)) (Lifetimes.initial [])
  rw [normalized_epoch, RetainedRelocation.lifetime] at moved
  simpa only [OperandNormalization.memory, Option.map_some] using moved

theorem peak (abase sbase epoch : Nat) : (ledger abase sbase epoch).peak ≤ 1358 := by
  rw [ledger, RetainedRelocation.peak]
  exact RetainedPreparation.physical_peak

theorem returned (abase sbase epoch : Nat) :
    ((ledger abase sbase epoch).live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (RetainedRelocation.rho abase sbase).qubit) :=
  RetainedRelocation.returned abase sbase epoch

theorem ready (abase sbase epoch : Nat) :
    ∀ lease ∈ (ledger abase sbase epoch).live, lease.busyUntil ≤ epoch+11396320 := by
  intro lease member
  have saved := (RetainedRelocation.proof abase sbase epoch).storage.returned_ready member
  simpa only [Nat.add_comm] using saved

noncomputable def protocol (abase sbase epoch : Nat) :
    PublicProtocolContract.Certificate (RetainedRelocation.declaration abase sbase) Input.timing env
      epoch (epoch+11396320) (atEpoch abase sbase epoch) := by
  apply PublicProtocolNormalization.certificate
  rw [normalized_epoch]
  simpa only [Nat.zero_add, Nat.add_comm] using RetainedRelocation.protocol abase sbase epoch

theorem machine_admission (abase sbase epoch : Nat) (supply : MachineContract.Supply)
    (qubits : 1358 ≤ supply.qubits)
    (room : ∀ axis, RetainedServices.parent.profile.capacity axis ≤ MachineContract.capacity supply axis) :
    MachineContract.check Input.timing env supply (ledger abase sbase epoch).peak
      (atEpoch abase sbase epoch) (VerifiedResources.factoryDemand []) = true := by
  rw [← RegisterOffsetResource.machine env (fun _ ↦ 0) (fun _ ↦ 0) Input.timing
    (atEpoch abase sbase epoch) [] supply (ledger abase sbase epoch).peak]
  change MachineContract.check Input.timing env supply (ledger abase sbase epoch).peak
    ((atEpoch abase sbase epoch).map (OperandNormalization.operation env)) (VerifiedResources.factoryDemand []) = true
  rw [normalized_epoch]
  exact RetainedRelocation.machine_admission abase sbase epoch supply qubits room

theorem completion (abase sbase epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) =
      TextResourceAudit.completionNs Input.timing env (RetainedRelocation.operations abase sbase epoch) := by
  rw [← normalized_epoch]
  exact (RegisterOffsetResource.completion env (fun _ ↦ 0) (fun _ ↦ 0) Input.timing
    (atEpoch abase sbase epoch)).symm

theorem upper (abase sbase epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) ≤ epoch+11396320 := by
  rw [completion]
  exact RetainedRelocation.upper abase sbase epoch

theorem ssa (abase sbase epoch : Nat) : WholeTraceSSA.check env (atEpoch abase sbase epoch) = true := by
  apply OperandNormalization.ssa
  rw [normalized_epoch]
  exact RetainedRelocation.ssa abase sbase epoch

theorem routing_work (abase sbase epoch : Nat) :
    ProgramResourceBounds.work Input.timing env [] .routing (atEpoch abase sbase epoch) = 116922000 := by
  rw [OperandNormalization.work, normalized_epoch]
  exact RetainedRelocation.routing_work abase sbase epoch

/-- Every changed capacity is checked against the saved complete service envelope.
For lower bounds the actual candidate's capacity, not that envelope, is used. -/
theorem routing_capacity_floor (abase sbase epoch : Nat)
    {supply : MachineContract.Supply} {candidate : List SysOp} {qubits : Nat}
    (same : ProgramResourceBounds.SameInstructions (atEpoch abase sbase epoch) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (admitted : MachineContract.check Input.timing env supply qubits candidate
      (VerifiedResources.factoryDemand []) = true) :
    116922000 ≤ supply.routedQubitsPerUs *
      (TextResourceAudit.completionNs Input.timing env candidate - epoch) := by
  have lower := ServiceWorkInterval.every_schedule same admitted .routing epoch begins
  rw [routing_work] at lower
  exact lower

theorem every_schedule (abase sbase epoch : Nat) {candidate : List SysOp} {after : Lifetimes.Ledger}
    (same : ProgramResourceBounds.SameInstructions (atEpoch abase sbase epoch) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (ran : Lifetimes.run Input.timing env candidate (Lifetimes.initial []) = some after)
    (ports : (after.live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (RetainedRelocation.rho abase sbase).qubit))
    (admitted : MachineContract.check Input.timing env Input.supply after.peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    729 ≤ after.peak ∧ epoch+9743500 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have qubits := ReadyPortStorage.returned_floor (Lifetimes.initial_live_le_peak []) ran ports
  rw [List.length_map, PreparationLoopMemory.resident_count] at qubits
  have time := routing_capacity_floor abase sbase epoch same begins admitted
  change 116922000 ≤ 12 * (_-epoch) at time
  exact ⟨qubits, by omega⟩

/-- The schedule-independent lower class is inhabited by the concrete source
expansion whose upper bound, returned ports and full machine admission are proved. -/
theorem realized_bounds (abase sbase epoch : Nat) :
    729 ≤ (ledger abase sbase epoch).peak ∧ (ledger abase sbase epoch).peak ≤ 1358 ∧
    epoch+9743500 ≤ TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) ∧
    TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) ≤ epoch+11396320 := by
  have lower := every_schedule abase sbase epoch (List.Perm.refl _) (by
      intro actual member
      obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_add_left _ _) (lifetime abase sbase epoch) (returned abase sbase epoch)
    (machine_admission abase sbase epoch Input.supply (by decide) (by intro axis; cases axis <;> decide))
  exact ⟨lower.1, peak abase sbase epoch, lower.2, upper abase sbase epoch⟩

/-- Record effects are exactly the interface written beside this gadget in the
SysProg file, instantiated in its two actual formal parameters. -/
noncomputable def authored_protocol (abase sbase epoch : Nat) :
    PublicProtocolContract.Certificate
      (RelocationInput.declaration.instantiate (envOf (RelocatedSource.bindings abase sbase)))
      Input.timing env epoch (epoch+11396320) (atEpoch abase sbase epoch) := by
  rw [RelocatedSource.bindings, RelocationInput.public_interface]
  exact protocol abase sbase epoch

theorem machine_binding : AuthoredResourceSpec.machineBinds RelocationInput.machineFields
    RelocationInput.program Input.timing Input.supply = true := Input.machine_bound

theorem authored_lower :
    AuthoredResourceSpec.required RelocationInput.fields "prepareYReturn_peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required RelocationInput.fields "prepareYReturn_runtime_ns_min" = some 9743500 :=
  ⟨rfl, rfl⟩

/-- A non-vacuous resource conclusion tied to the actual source, actual authored
budget and machine, with fresh ready returns and both resource inequalities.
Opaque parent-call assembly is deliberately a separate obligation. -/
theorem source_resource_contract (abase sbase epoch : Nat) :
    AuthoredResourceSpec.machineBinds RelocationInput.machineFields
      RelocationInput.program Input.timing Input.supply = true ∧
    AuthoredResourceSpec.readBudget RelocationInput.fields "prepareYReturn_" =
      some (⟨1358, 11396320⟩ : AuthoredResourceSpec.Budget) ∧
    Expands RelocationInput.program.gadgets [] (RelocatedSource.bindings abase sbase)
      ["prepareYReturn"] epoch RelocationInput.gadget.body (atEpoch abase sbase epoch) ∧
    Lifetimes.run Input.timing env (atEpoch abase sbase epoch) (Lifetimes.initial []) =
      some (ledger abase sbase epoch) ∧
    MachineContract.check Input.timing env Input.supply (ledger abase sbase epoch).peak
      (atEpoch abase sbase epoch) (VerifiedResources.factoryDemand []) = true ∧
    WholeTraceSSA.check env (atEpoch abase sbase epoch) = true ∧
    ((ledger abase sbase epoch).live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (RetainedRelocation.rho abase sbase).qubit) ∧
    (∀ lease ∈ (ledger abase sbase epoch).live, lease.busyUntil ≤ epoch+11396320) ∧
    729 ≤ (ledger abase sbase epoch).peak ∧ (ledger abase sbase epoch).peak ≤ 1358 ∧
    epoch+9743500 ≤ TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) ∧
    TextResourceAudit.completionNs Input.timing env (atEpoch abase sbase epoch) ≤ epoch+11396320 :=
  ⟨machine_binding, RelocationInput.gadget_budget, RelocatedOperations.source abase sbase epoch _ (by decide),
    lifetime abase sbase epoch,
    machine_admission abase sbase epoch Input.supply (by decide) (by intro axis; cases axis <;> decide),
    ssa abase sbase epoch, returned abase sbase epoch, ready abase sbase epoch,
    realized_bounds abase sbase epoch⟩

#verify_clean lifetime
#verify_clean peak
#verify_clean returned
#verify_clean ready
#verify_clean protocol
#verify_clean machine_admission
#verify_clean completion
#verify_clean upper
#verify_clean ssa
#verify_clean routing_work
#verify_clean routing_capacity_floor
#verify_clean every_schedule
#verify_clean realized_bounds
#verify_clean authored_protocol
#verify_clean machine_binding
#verify_clean authored_lower
#verify_clean source_resource_contract
end FormalRV.Examples.GE2021PreparationShared.RelocatedResources
