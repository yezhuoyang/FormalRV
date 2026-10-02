import FormalRV.Examples.GuardedInstrument.MixedSuffixSource

/-! Mandatory decoder work and actual classical traffic for every mixed guarded path.
Work bounds quantify independent admitted reschedulings and their machine capacities.
Traffic-volume bounds do not charge the padding introduced by integral rate reservations. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixWork
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedCallInterface
open NestedState MixedSuffixAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def volume (ops : List SysOp) := (ops.map (MachineContract.transferUnits env .classical)).sum
def decoderWork (ops : List SysOp) := ProgramResourceBounds.work timing env [] .decoders ops

theorem work_append (a b : List SysOp) : decoderWork (a ++ b) = decoderWork a + decoderWork b := by
  simp [decoderWork, ProgramResourceBounds.work]

theorem volume_append (a b : List SysOp) : volume (a ++ b) = volume a + volume b := by
  simp [volume]

theorem call_facts (n i : Nat) (group : CertifiedGroup timing env (VerifiedResources.factoryDemand []))
    (evidence : GuardedCallContracts.CallEvidence timing env (VerifiedResources.factoryDemand [])
      interfaces (fun _ ↦ Protocol.initial []) (callLanguage n)
      (GuardedMixedCallAssembly.summaries interfaces) i group) :
    decoderWork group.ops = 2000 ∧ volume group.ops = 6 := by
  obtain ⟨events, permitted, implementation, rfl, _⟩ := evidence
  obtain ⟨service, facts⟩ := NestedServices.batch_service n (2 * i) (ticks i) events permitted
  have same := SystemPathReification.unique implementation.body.reifies service.reifies
  change decoderWork implementation.body.ops = _ ∧ volume implementation.body.ops = _
  rw [same]
  exact ⟨facts.2, facts.1⟩

theorem tail_facts (i : Nat) : decoderWork (suffix i).ops = 0 ∧ volume (suffix i).ops = count i := by
  constructor <;>
    simp [decoderWork, volume, suffix, tailOps, tailOp, rawTail, SystemGuardRead.operation,
      Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx,
      ProgramResourceBounds.work, MachineContract.weight, wDecodeAt, wDecode,
      VerifiedResources.factoryDemand, VerifiedResources.factoryFor, opHoldNsAt, opHoldNs,
      MachineContract.transferUnits, bandBits, RecordBand.lenOf, nexpr_eval, Function.comp_def]

theorem interleaved_facts (n : Nat) (indices : List Nat)
    (groups : List (CertifiedGroup timing env (VerifiedResources.factoryDemand [])))
    (evidence : List.Forall₂ (GuardedCallContracts.CallEvidence timing env
      (VerifiedResources.factoryDemand []) interfaces (fun _ ↦ Protocol.initial [])
      (callLanguage n) (GuardedMixedCallAssembly.summaries interfaces)) indices groups) :
    decoderWork ((GuardedMixedCallAssembly.interleave suffix indices groups).flatMap
      CertifiedGroup.ops) = 2000 * indices.length ∧
    volume ((GuardedMixedCallAssembly.interleave suffix indices groups).flatMap CertifiedGroup.ops) =
      6 * indices.length + (indices.map count).sum := by
  induction evidence with
  | nil => exact ⟨rfl, rfl⟩
  | @cons i group indices groups head tail ih =>
      obtain ⟨decoded, traffic⟩ := call_facts n i group head
      obtain ⟨tailDecoded, tailTraffic⟩ := tail_facts i
      simp only [GuardedMixedCallAssembly.interleave, List.flatMap_cons, work_append,
        volume_append, decoded, traffic, tailDecoded, tailTraffic, ih.1, ih.2,
        List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem count_sum (n : Nat) : ((List.range n).map count).sum = n + n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      unfold count
      omega

theorem path_facts (n : Nat) (events : List Event) (permitted : MixedSuffixAssembly.programLanguage n events)
    (ops : List SysOp) (reified : Reifies events ops) :
    decoderWork ops = 2000 * n ∧ volume ops = 7 * n + n / 2 := by
  obtain ⟨groups, evidence, actual, _, _⟩ := assembled n events permitted
  rw [SystemPathReification.unique reified actual]
  obtain ⟨decoded, traffic⟩ := interleaved_facts n (List.range n) groups evidence
  rw [List.length_range] at decoded traffic
  rw [count_sum] at traffic
  exact ⟨decoded, by omega⟩

theorem every_schedule (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) (ops : List SysOp)
    (reified : Reifies events ops) (machine : MachineContract.Supply) (body : SysProg)
    (candidate : VerifiedResources.Certificate timing env machine [] 1 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) (finish : Nat)
    (ends : TextResourceAudit.completionNs timing env candidate.ops ≤ finish) :
    1 ≤ candidate.ledger.peak ∧ 2000 * n ≤ machine.decoders * finish ∧
      (7 * n + n / 2) * 1000 ≤ machine.classicalBitsPerUs * finish := by
  obtain ⟨decoded, traffic⟩ := path_facts n events permitted ops reified
  have windows := (TextResourceAudit.completion_le_iff _ _ _ _).mp ends
  have decoderBound := ProgramResourceBounds.every_schedule_work_floor ops candidate same
    .decoders finish windows
  have trafficBound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish windows
  change decoderWork ops ≤ machine.decoders * finish at decoderBound
  change volume ops * 1000 ≤ machine.classicalBitsPerUs * finish at trafficBound
  rw [decoded] at decoderBound
  rw [traffic] at trafficBound
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, decoderBound, trafficBound⟩

theorem path_window (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) (ops : List SysOp)
    (reified : Reifies events ops) : TextResourceAudit.completionNs timing env ops ≤ ticks n := by
  obtain ⟨calls, _, actual, admitted, _⟩ := assembled n events permitted
  rw [SystemPathReification.unique reified actual]
  have inside := (ReservationAdmission.parentFits_sound admitted).2.1
  exact (TextResourceAudit.completion_le_iff _ _ _ _).mpr
    (fun window member ↦ (windows_within_parent _ _ inside window member).2)

theorem all_machine_services (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) (ops : List SysOp)
    (reified : Reifies events ops) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis
      (extra := VerifiedResources.factoryDemand []))
      (MachineContract.traceWindows timing env ops) time ≤
        MachineContract.capacity NestedResources.supply axis := by
  obtain ⟨calls, _, actual, admitted, _⟩ := assembled n events permitted
  rw [SystemPathReification.unique reified actual]
  have reserved := (ReservationAdmission.parentFits_sound admitted).2.2 axis time
  have capacity : (⟨0, ticks n, NestedServices.profile⟩ : Reservation).load axis time ≤
      MachineContract.capacity NestedResources.supply axis := by
    unfold Reservation.load
    split
    · exact NestedResources.profile_fits axis
    · exact Nat.zero_le _
  exact (grouped_load_bound _ axis time).trans (reserved.trans capacity)

#verify_clean work_append
#verify_clean volume_append
#verify_clean call_facts
#verify_clean tail_facts
#verify_clean interleaved_facts
#verify_clean count_sum
#verify_clean path_facts
#verify_clean every_schedule
#verify_clean path_window
#verify_clean all_machine_services
end FormalRV.Examples.GuardedInstrument.MixedSuffixWork
