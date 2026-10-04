import FormalRV.Examples.GE2021Readout.FinalizationSource
import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! Check only the five-operation suffix over its 55 ancillas. All resident data are framed
symbolically, and the actual caller's previous peak and allocation order are preserved. -/
namespace FormalRV.Examples.GE2021Readout.FinalizationLifetime
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
open FinalizationSource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option Elab.async false

def inputs := (List.range 55).map (fun i ↦ (Reg.anc, i))
sys_ledger localAfter := run Input.timing program.env physical (initial inputs)

theorem local_run : run Input.timing program.env physical (initial inputs) = some localAfter := by
  decide +kernel

theorem local_return : localAfter = ⟨[], 55, 29268715⟩ := by rfl

theorem ancilla_only : ∀ op ∈ physical, ∀ key ∈ LifetimeFrame.touched program.env op,
    key.1 = .anc := by
  have checked : physical.all (fun op ↦ (LifetimeFrame.touched program.env op).all
      (fun key ↦ key.1 == .anc)) = true := by decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using checked

def reference (data : Nat) :=
  LifetimeFraming.framed (initial (VerifiedResources.dataInputs data)).live localAfter

theorem framed_run (data : Nat) : run Input.timing program.env physical
    (initial (VerifiedResources.dataInputs data ++ inputs)) = some (reference data) := by
  have apart : LifetimeFraming.apart program.env
      (initial (VerifiedResources.dataInputs data)).live physical := by
    intro op member key touched present
    simp only [initial, List.map_map, Function.comp_def, List.map_id'] at present
    obtain ⟨i, _, equal⟩ := List.mem_map.mp present
    have tag := ancilla_only op member key touched
    have dataTag := congrArg Prod.fst equal
    simp only at dataTag
    rw [← dataTag] at tag
    contradiction
  have saved := LifetimeFraming.run_framed local_run apart
  simpa only [reference, LifetimeFraming.framed, initial, List.map_append,
    List.length_append, List.length_map] using saved

theorem later : ∀ op ∈ physical, 29141640 ≤ op.startAt.toNs program.env := by
  simp [physical, decoder, surgeryDecoder, measurement, releaseMany, releaseOne, SurgeryLeaf.op,
    Time.toNs, nexpr_eval]

/-- A caller supplies only its ready ports; no check of its large earlier trace is repeated. -/
theorem enter (data bound : Nat) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (VerifiedResources.dataInputs data ++ inputs)
      29141640 bound memory history) :
    ∃ after, run Input.timing program.env physical memory = some after ∧
      (after.live.map Lease.key).Perm (VerifiedResources.dataInputs data) ∧
      after.peak ≤ bound ∧ VerifiedResources.closed after = true ∧
      (∀ lease ∈ after.live, lease.busyUntil ≤ 29268715) ∧ after.lastStart ≤ 29268715 := by
  obtain ⟨after, ran, related, peak, ports, _⟩ :=
    LifetimeLeaseRefinement.run_on_ready_permuted (framed_run data) later before.ports
      before.ready.ready before.ready.memoryClock (by simpa using before.ready.sane)
  have outputPorts : (after.live.map Lease.key).Perm (VerifiedResources.dataInputs data) := by
    simpa only [reference, LifetimeFraming.framed, local_return, List.append_nil, initial,
      List.map_map, Function.comp_def, List.map_id'] using ports
  have localPeak : (reference data).peak = data+55 := by
    simp [reference, LifetimeFraming.framed, local_return, initial, VerifiedResources.dataInputs]
  have room : data+55 ≤ memory.peak := by
    have count := before.ports.length_eq
    have sane := before.ready.sane
    simp only [List.length_append, List.length_map, VerifiedResources.dataInputs,
      inputs, List.length_range] at count sane
    omega
  refine ⟨after, ran, outputPorts, ?_, ?_, ?_, ?_⟩
  · rw [peak, localPeak, max_eq_left room]
    exact before.ready.peak
  · apply List.all_eq_true.mpr
    intro lease member
    have present := outputPorts.mem_iff.mp (List.mem_map.mpr ⟨lease, member, rfl⟩)
    obtain ⟨i, _, equal⟩ := List.mem_map.mp present
    exact beq_iff_eq.mpr (congrArg Prod.fst equal).symm
  · intro lease member
    have present := related.live.mem_iff.mp
      (List.mem_map.mpr ⟨lease, member, rfl⟩)
    simp only [LifetimeReadiness.normalize, LifetimeFraming.remembering, reference,
      LifetimeFraming.framed, local_return, List.append_nil, initial, List.map_map,
      Function.comp_def] at present
    obtain ⟨key, _, same⟩ := List.mem_map.mp present
    have busy := congrArg Lease.busyUntil same
    change max 29141640 0 = max 29141640 lease.busyUntil at busy
    omega
  · have clock := related.clock
    change max 29141640 after.lastStart = max 29141640 (reference data).lastStart at clock
    rw [reference, LifetimeFraming.framed, local_return] at clock
    dsimp at clock
    omega

#verify_clean local_run
#verify_clean local_return
#verify_clean ancilla_only
#verify_clean framed_run
#verify_clean later
#verify_clean enter
end FormalRV.Examples.GE2021Readout.FinalizationLifetime
