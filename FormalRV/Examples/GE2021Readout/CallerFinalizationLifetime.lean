import FormalRV.Examples.GE2021Readout.CallerFinalizationGeometry
import FormalRV.QParamSpecSys.CallExecution.ReadyReleaseExecution

/-! The five actual cleanup instructions release the caller's 55 surgery ancillas.
Only the fixed cleanup footprint is checked; all resident data and prior peaks are framed. -/
namespace FormalRV.Examples.GE2021Readout.CallerFinalizationLifetime
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
open CallerFinalizationGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false

def inputs (i : Nat) := (List.range 55).map (fun j ↦ (Reg.anc, j+78679*i))
def localAfter (i : Nat) : Ledger := ⟨[], 55, endAt i⟩

theorem local_run (i : Nat) (legal : i < 3) :
    run Input.timing program.env (physical i) (initial (inputs i)) = some (localAfter i) := by
  interval_cases i <;> decide +kernel

theorem caller_ports (i : Nat) (legal : i < 3) : CallerPrefixInstances.outputs i =
    CallerPrefixInstances.resident ++ inputs i := by
  simp only [CallerPrefixInstances.outputs, CallerPrefixInstances.ancillas,
    List.map_map, Function.comp_def, CallerPrefixExecution.mapping,
    RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
    CallerPrefixNormalization.quantum, LeafTemplate.qDelta,
    (CallerPrefixInstances.coordinates i legal).2.1, inputs]

theorem apart (i : Nat) (legal : i < 3) : LifetimeFraming.apart program.env
    (initial CallerPrefixInstances.resident).live (physical i) := by
  have only : ∀ op ∈ physical i, ∀ key ∈ LifetimeFrame.touched program.env op,
      key.1 = .anc := by
    have checked : (physical i).all (fun op ↦ (LifetimeFrame.touched program.env op).all
        (fun key ↦ key.1 == .anc)) = true := by interval_cases i <;> decide +kernel
    simpa only [List.all_eq_true, beq_iff_eq] using checked
  intro op member key touched present
  simp only [initial, List.map_map, Function.comp_def, List.map_id'] at present
  obtain ⟨j, _, equal⟩ := List.mem_map.mp present
  have tag := only op member key touched
  have dataTag := congrArg Prod.fst equal
  change Reg.data = key.1 at dataTag
  rw [← dataTag] at tag
  contradiction

theorem later (i : Nat) (legal : i < 3) :
    ∀ op ∈ physical i, CallerMaintenanceGeometry.finish i ≤ op.startAt.toNs program.env := by
  interval_cases i <;>
    simp [physical, decoder, surgery, measurement, releaseMany, releaseOne,
      SurgeryLeaf.op, endAt, Time.toNs, nexpr_eval]

theorem enter (i : Nat) (legal : i < 3) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
      (CallerMaintenanceGeometry.finish i) 2871 memory history) :
    ∃ after, run Input.timing program.env (physical i) memory = some after ∧
      (after.live.map Lease.key).Perm CallerPrefixInstances.resident ∧
      after.peak ≤ 2871 ∧ VerifiedResources.closed after = true ∧
      (∀ lease ∈ after.live, lease.busyUntil ≤ endAt i) ∧ after.lastStart ≤ endAt i := by
  have entry := before
  rw [caller_ports i legal] at entry
  obtain ⟨after, ran, returned, peak, ready, clock⟩ := ReadyReleaseExecution.enter (finish := endAt i)
    (local_run i legal) rfl (by simp [localAfter, inputs]) (Nat.le_refl _)
    (by unfold endAt; omega) (later i legal) (apart i legal) entry
  refine ⟨after, ran, returned, peak, ReadyReleaseExecution.closed returned ?_, ready, clock⟩
  intro key member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  rfl

#verify_clean local_run
#verify_clean caller_ports
#verify_clean apart
#verify_clean later
#verify_clean enter
end FormalRV.Examples.GE2021Readout.CallerFinalizationLifetime
