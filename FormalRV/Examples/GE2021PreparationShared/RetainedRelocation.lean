import FormalRV.Examples.GE2021PreparationShared.RetainedClock
import FormalRV.QParamSpecSys.Public.PublicOffsetProtocol
import FormalRV.QParamSpecSys.Public.PublicOffsetRouting
import FormalRV.QParamSpecSys.Relocation.RegisterOffsetResource
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Reuse preparation at arbitrary register bases and entry times. All local proofs
are transported from the exact saved preparation implementation, including opaque children.
This module proves the relocated implementation contract. Binding the separately authored
parametric wrapper syntax to these instruction/action images is a distinct source obligation. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedRelocation
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput RetainedPreparation
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def quantum (base : Nat) : Reg → Nat | .anc => base | _ => 0
def classical (base : Nat) : CReg → Nat | .syndrome => base | _ => 0
def rho (abase sbase : Nat) := RegisterOffset.frameRenaming (quantum abase) (classical sbase)

def operations (abase sbase epoch : Nat) :=
  (ops.map (ClockTranslation.operation env epoch)).map
    (RegisterOffset.operation env (quantum abase) (classical sbase))

noncomputable def actions (abase sbase epoch : Nat) :=
  ((block [] (by rfl)).actions.map (CallMemoryClock.action env epoch)).map
    (PublicOffsetRouting.action env (quantum abase) (classical sbase))

def declaration (abase sbase : Nat) :=
  PublicOffsetInterface.declaration env (quantum abase) (classical sbase) RetainedInput.declaration

noncomputable def proof (abase sbase epoch : Nat) :
    CallContractAssembly.LocalProof Input.timing env RetainedInput.fields "prepareYReturn"
      (0 + epoch) (11396320 + epoch) (operations abase sbase epoch) (actions abase sbase epoch) :=
  (LocalContractClock.shift RetainedStorage.proof epoch).rebind (rho abase sbase)
    (RegisterOffset.images env (quantum abase) (classical sbase) _)
    (PublicOffsetRouting.actions env (quantum abase) (classical sbase) _)

theorem public_memory (abase sbase epoch : Nat) :
    GadgetInterfaceSpec.Matches (declaration abase sbase) env
      (SourceServices.memorySummary (proof abase sbase epoch).storage
        (proof abase sbase epoch).memory) := by
  rw [show SourceServices.memorySummary (proof abase sbase epoch).storage
        (proof abase sbase epoch).memory =
      IdentityTransport.frameSummary (rho abase sbase)
        (ClockTranslation.frameSummary epoch
          (SourceServices.memorySummary RetainedStorage.storage RetainedStorage.proof.memory)) from
    (IdentityTransport.memorySummary_image (rho abase sbase) env env
      (RegisterOffset.images env (quantum abase) (classical sbase) _)
      (PublicOffsetRouting.actions env (quantum abase) (classical sbase) _)
      (LocalContractClock.shift RetainedStorage.proof epoch).storage
      (LocalContractClock.shift RetainedStorage.proof epoch).memory).trans
        (congrArg (IdentityTransport.frameSummary (rho abase sbase))
          (LocalContractClock.summary RetainedStorage.storage RetainedStorage.proof.memory epoch))]
  exact PublicOffsetInterface.memory (quantum abase) (classical sbase)
    (PublicBoundaryClock.memory RetainedStorage.public_memory epoch)

noncomputable def memory (abase sbase epoch : Nat) :
    GadgetInterfaceSpec.MemoryEvidence (declaration abase sbase) Input.timing env
      RetainedInput.fields "prepareYReturn" (0 + epoch) (11396320 + epoch)
      (operations abase sbase epoch) (actions abase sbase epoch) :=
  ⟨proof abase sbase epoch, public_memory abase sbase epoch⟩

noncomputable def protocol (abase sbase epoch : Nat) :
    PublicProtocolContract.Certificate (declaration abase sbase) Input.timing env
      (0 + epoch) (11396320 + epoch) (operations abase sbase epoch) :=
  PublicOffsetProtocol.certificate (quantum abase) (classical sbase)
    (PublicBoundaryClock.closed_protocol RetainedRecords.certificate (by rfl)
      RetainedClock.nonempty epoch) (by rfl) (by
        intro empty
        exact RetainedClock.nonempty (List.map_eq_nil_iff.mp empty))

theorem routing (abase sbase epoch : Nat) :
    PublicRoutingContract.Admitted Input.timing env (actions abase sbase epoch) :=
  PublicOffsetRouting.admitted (rho abase sbase)
    (PublicOffsetRouting.actions env (quantum abase) (classical sbase) _)
    (PublicBoundaryClock.routing RetainedRouting.admitted epoch)

theorem lifetime (abase sbase epoch : Nat) :
    Lifetimes.run Input.timing env (operations abase sbase epoch) (Lifetimes.initial []) =
      some (proof abase sbase epoch).storage.ledger := by
  have ran := IdentityTransport.memory_run (rho abase sbase) Input.timing
    (RegisterOffset.images env (quantum abase) (classical sbase)
      (ops.map (ClockTranslation.operation env epoch))) (Lifetimes.initial [])
  rw [RetainedClock.lifetime] at ran
  simpa only [IdentityTransport.memory_initial, List.map_nil] using ran

theorem peak (abase sbase epoch : Nat) :
    (proof abase sbase epoch).storage.ledger.peak = ledger.peak := by
  change (RetainedClock.storage epoch).ledger.peak = ledger.peak
  exact ClockLifetimeContract.shift_peak RetainedStorage.storage epoch

theorem reserved_peak (abase sbase epoch : Nat) :
    (proof abase sbase epoch).memory.final.peak = 1358 := by
  simp only [proof, CallContractAssembly.LocalProof.rebind, IdentityTransport.localMemory_final,
    IdentityTransport.frameState]
  exact (LocalContractClock.memory_peak RetainedStorage.proof.memory epoch).trans
    RetainedStorage.reserved_exact

theorem returned (abase sbase epoch : Nat) :
    ((proof abase sbase epoch).storage.ledger.live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (rho abase sbase).qubit) := by
  change (((RetainedClock.storage epoch).ledger.live.map
      (IdentityTransport.lease (rho abase sbase))).map Lifetimes.Lease.key).Perm _
  have keys : ((RetainedClock.storage epoch).ledger.live.map
      (IdentityTransport.lease (rho abase sbase))).map Lifetimes.Lease.key =
      ((RetainedClock.storage epoch).ledger.live.map Lifetimes.Lease.key).map
        (rho abase sbase).qubit := by rw [List.map_map, List.map_map]; rfl
  rw [keys, RetainedClock.storage, ClockLifetimeContract.shift_keys]
  exact RetainedPreparation.ports.map (rho abase sbase).qubit

theorem machine_admission (abase sbase epoch : Nat) (supply : MachineContract.Supply)
    (qubits : 1358 ≤ supply.qubits)
    (room : ∀ axis, RetainedServices.parent.profile.capacity axis ≤
      MachineContract.capacity supply axis) :
    MachineContract.check Input.timing env supply (proof abase sbase epoch).storage.ledger.peak
      (operations abase sbase epoch) (VerifiedResources.factoryDemand []) = true := by
  change MachineContract.check Input.timing env supply (RetainedClock.storage epoch).ledger.peak
    ((ops.map (ClockTranslation.operation env epoch)).map
      (RegisterOffset.operation env (quantum abase) (classical sbase)))
    (VerifiedResources.factoryDemand []) = true
  rw [RegisterOffsetResource.machine]
  exact RetainedClock.machine_admission epoch supply qubits room

theorem upper (abase sbase epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env (operations abase sbase epoch) ≤
      epoch + 11396320 := by
  rw [operations, RegisterOffsetResource.completion, ← RetainedClock.exact_ops]
  exact RetainedClock.upper epoch

theorem routing_work (abase sbase epoch : Nat) :
    ProgramResourceBounds.work Input.timing env [] .routing (operations abase sbase epoch) =
      116922000 := by
  rw [operations, RegisterOffsetResource.work, ServiceWorkTransport.shift]
  exact RetainedStorage.routing_work

theorem original_ssa : WholeTraceSSA.check env ops = true := by
  apply WholeTraceSSA.of_histories
  · rw [RetainedStorage.allocation_history]
    exact List.nodup_range.map (fun _ _ same ↦ congrArg Prod.snd same)
  · exact ProtocolSSA.all_writes_unique RetainedPreparation.protocol.choose_spec.1 (by
      simp [Protocol.initial])

theorem ssa (abase sbase epoch : Nat) :
    WholeTraceSSA.check env (operations abase sbase epoch) = true := by
  apply RegisterOffset.ssa
  exact WholeTraceSSA.retimed_checked
    (fun op ↦ (ClockTranslation.operation env epoch op).startAt) original_ssa

/-- The lower-bound inequality can be reused immediately when routing capacity is
changed. It is a necessary condition on every admitted schedule, not a new schedule. -/
theorem routing_capacity_floor (abase sbase epoch : Nat)
    {supply : MachineContract.Supply} {candidate : List SysOp} {qubits : Nat}
    (same : ProgramResourceBounds.SameInstructions (operations abase sbase epoch) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (admitted : MachineContract.check Input.timing env supply qubits candidate
      (VerifiedResources.factoryDemand []) = true) :
    116922000 ≤ supply.routedQubitsPerUs *
      (TextResourceAudit.completionNs Input.timing env candidate - epoch) := by
  have lower := ServiceWorkInterval.every_schedule same admitted .routing epoch begins
  rw [routing_work] at lower
  exact lower

/-- All admitted retimings and reorderings of this relocated implementation satisfy
the lower bound. The supplied candidate is not required to use the saved schedule. -/
theorem every_schedule (abase sbase epoch : Nat) {candidate : List SysOp} {after : Lifetimes.Ledger}
    (same : ProgramResourceBounds.SameInstructions (operations abase sbase epoch) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (ran : Lifetimes.run Input.timing env candidate (Lifetimes.initial []) = some after)
    (ports : (after.live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (rho abase sbase).qubit))
    (admitted : MachineContract.check Input.timing env Input.supply after.peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    729 ≤ after.peak ∧
      epoch + 9743500 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have qubits := ReadyPortStorage.returned_floor (Lifetimes.initial_live_le_peak []) ran ports
  rw [List.length_map, PreparationLoopMemory.resident_count] at qubits
  have time := ServiceWorkInterval.every_schedule same admitted .routing epoch begins
  rw [routing_work] at time
  change 116922000 ≤ 12 * (_ - epoch) at time
  exact ⟨qubits, by omega⟩

theorem realized_bounds (abase sbase epoch : Nat) :
    729 ≤ (proof abase sbase epoch).storage.ledger.peak ∧
      (proof abase sbase epoch).storage.ledger.peak ≤ 1358 ∧
      epoch + 9743500 ≤ TextResourceAudit.completionNs Input.timing env (operations abase sbase epoch) ∧
      TextResourceAudit.completionNs Input.timing env (operations abase sbase epoch) ≤ epoch + 11396320 := by
  have lower := every_schedule abase sbase epoch (List.Perm.refl _) (by
      intro actual member
      obtain ⟨shifted, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨op, _, rfl⟩ := List.mem_map.mp present
      exact Nat.le_add_left _ _) (lifetime abase sbase epoch) (returned abase sbase epoch)
    (machine_admission abase sbase epoch Input.supply (by decide)
      (by intro axis; cases axis <;> decide))
  exact ⟨lower.1, (peak abase sbase epoch).trans_le physical_peak, lower.2, upper abase sbase epoch⟩

#verify_clean proof
#verify_clean public_memory
#verify_clean memory
#verify_clean protocol
#verify_clean routing
#verify_clean lifetime
#verify_clean peak
#verify_clean reserved_peak
#verify_clean returned
#verify_clean machine_admission
#verify_clean upper
#verify_clean routing_work
#verify_clean original_ssa
#verify_clean ssa
#verify_clean routing_capacity_floor
#verify_clean every_schedule
#verify_clean realized_bounds
end FormalRV.Examples.GE2021PreparationShared.RetainedRelocation
