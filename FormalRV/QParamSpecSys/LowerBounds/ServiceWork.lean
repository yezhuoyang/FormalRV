import FormalRV.QParamSpecSys.Services.BandwidthVolume

/-! Timing-sensitive work summaries derived from the canonical resource weights. These are lower
bounds for admitted retimings of the same instructions and fixed factory contracts. Upper gadget
profiles are not substituted for the instructions' work. No resource checker is redefined.
-/
namespace FormalRV.QParamSpecSys.ServiceWork
open FormalRV.System.SysProg MachineContract VerifiedResources
set_option autoImplicit false

def isGate1 (op : SysOp) : Bool := match op.kind with | .gate1q _ => true | _ => false
def isGate2 (op : SysOp) : Bool := match op.kind with | .gate2q _ => true | _ => false
def isDecoder (op : SysOp) : Bool := match op.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => true | _ => false
def isFactory (op : SysOp) : Bool := match op.kind with | .requestMagic _ => true | _ => false

def internal (factories : List FactoryFootprint) (axis : Axis) (ops : List SysOp) : Nat :=
  (ops.map (factoryDemand factories axis)).sum

/-- Explicit input transfer occupies the decoder slot in addition to compute latency. -/
def decoderInputs (env : String → Nat) (ops : List SysOp) : Nat :=
  (ops.map fun op ↦ match op.kind with
    | .decodeSyndromeInput _ input => input.eval env
    | _ => 0).sum

theorem gates (timing : SysParams) (env : String → Nat) (factories : List FactoryFootprint)
    (ops : List SysOp) :
    ProgramResourceBounds.work timing env factories .gates ops =
      ops.countP isGate1 * timing.gate1qNs + ops.countP isGate2 * timing.gate2qNs +
      internal factories .gates ops * timing.magicLatencyNs := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work, internal]
  | cons op ops ih =>
    cases kind : op.kind <;>
      simp [ProgramResourceBounds.work, internal, isGate1, isGate2,
        weight, wGate, factoryDemand, opHoldNsAt, opHoldNs, kind, Nat.add_mul] at ih ⊢ <;> omega

theorem factory_slot_extra_zero (contracts : List FactoryFootprint) (op : SysOp) :
    factoryDemand contracts .factories op = 0 := by
  cases kind : op.kind <;> simp [factoryDemand, kind]
  split <;> rfl

theorem factories (timing : SysParams) (env : String → Nat) (contracts : List FactoryFootprint)
    (ops : List SysOp) (supported : ops.all (VerifiedResources.supported env) = true) :
    ProgramResourceBounds.work timing env contracts .factories ops =
      ops.countP isFactory * timing.magicLatencyNs := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work]
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    obtain ⟨head, tail⟩ := supported
    have rest := ih tail
    cases kind : op.kind <;>
      simp [ProgramResourceBounds.work, isFactory, weight, wMagicAt, wMagic,
        factory_slot_extra_zero, opHoldNsAt, opHoldNs, kind, Nat.add_mul] at rest ⊢
    all_goals try { simp [VerifiedResources.supported, kind] at head }
    all_goals omega

theorem decoders (timing : SysParams) (env : String → Nat) (factories : List FactoryFootprint)
    (ops : List SysOp) (supported : ops.all (VerifiedResources.supported env) = true) :
    ProgramResourceBounds.work timing env factories .decoders ops =
      ops.countP isDecoder * timing.decoderLatencyNs + decoderInputs env ops +
      internal factories .decoders ops * timing.magicLatencyNs := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work, internal, decoderInputs]
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    obtain ⟨head, tail⟩ := supported
    have rest := ih tail
    cases kind : op.kind <;>
      simp [ProgramResourceBounds.work, internal, decoderInputs, isDecoder, weight,
        wDecodeAt, factoryDemand, opHoldNsAt, opHoldNs, kind, Nat.add_mul] at rest ⊢
    all_goals try { simp [VerifiedResources.supported, kind] at head }
    all_goals omega

/-- The old count-times-latency expression remains a lower bound, including explicit-input jobs. -/
theorem decoders_lower (timing : SysParams) (env : String → Nat)
    (factories : List FactoryFootprint) (ops : List SysOp)
    (supported : ops.all (VerifiedResources.supported env) = true) :
    ops.countP isDecoder * timing.decoderLatencyNs +
      internal factories .decoders ops * timing.magicLatencyNs ≤
        ProgramResourceBounds.work timing env factories .decoders ops := by
  rw [decoders timing env factories ops supported]
  omega

/-- Explicit transfer volume and internal factory reservations both contribute; neither is lost
when a batch changes size or a service latency changes. Integer rounding may add further work. -/
theorem transfer_with_internal (timing : SysParams) (env : String → Nat)
    (factories : List FactoryFootprint) (axis : Axis) (ops : List SysOp)
    (durations : ops.all (timed timing env) = true) :
    (ops.map (transferUnits env axis)).sum * 1000 +
      internal factories axis ops * timing.magicLatencyNs ≤
      ProgramResourceBounds.work timing env factories axis ops := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work, internal]
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at durations
    obtain ⟨head, tail⟩ := durations
    have base := transfer_work_covered timing env axis op (fun _ _ ↦ 0) head
    have rest := ih tail
    have extraHold : factoryDemand factories axis op * opHoldNsAt timing env op.kind =
        factoryDemand factories axis op * timing.magicLatencyNs := by
      cases kind : op.kind <;> simp [factoryDemand, kind, opHoldNsAt, opHoldNs]
    have charged : transferUnits env axis op * 1000 +
        factoryDemand factories axis op * timing.magicLatencyNs ≤
        weight timing env axis op (factoryDemand factories) * opHoldNsAt timing env op.kind := by
      rw [← extraHold]
      simpa only [weight, Nat.add_zero, Nat.add_mul] using
        Nat.add_le_add_right base (factoryDemand factories axis op * opHoldNsAt timing env op.kind)
    simpa only [ProgramResourceBounds.work, internal, List.map_cons, List.sum_cons,
      Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.add_le_add charged rest

/-- Factory reservations are attached to instructions, so retiming preserves their sum. -/
theorem internal_invariant (factories : List FactoryFootprint) (axis : Axis)
    {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate) :
    internal factories axis candidate = internal factories axis original := by
  have equal := (same.map (factoryDemand factories axis)).sum_eq
  simpa [internal, List.map_map, ProgramResourceBounds.withoutStart, factoryDemand] using equal

/-- All admissible schedules pay for both transferred payloads and factory-internal traffic.
The quantified machine timing and capacity need not equal the original printed schedule's. -/
theorem every_schedule_transfer_with_internal {timing : SysParams} {env : String → Nat}
    {supply : Supply} {factories : List FactoryFootprint} {dataWidth : Nat} {program : SysProg}
    (original : List SysOp)
    (candidate : Certificate timing env supply factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions original candidate.ops)
    (axis : Axis) (finish : Nat)
    (ends : ∀ window ∈ traceWindows timing env candidate.ops, window.2.1 ≤ finish) :
    (original.map (transferUnits env axis)).sum * 1000 +
      internal factories axis original * timing.magicLatencyNs ≤ capacity supply axis * finish := by
  have accepted := candidate.capacity
  simp only [check, Bool.and_eq_true] at accepted
  have lower := transfer_with_internal timing env factories axis candidate.ops accepted.1.1
  rw [transfer_volume_invariant env axis same, internal_invariant factories axis same] at lower
  exact lower.trans (ProgramResourceBounds.work_le_capacity_time candidate axis finish ends)

#verify_clean internal_invariant
#verify_clean every_schedule_transfer_with_internal
#verify_clean gates
#verify_clean factories
#verify_clean decoders
#verify_clean decoders_lower
#verify_clean transfer_with_internal
end FormalRV.QParamSpecSys.ServiceWork
