import FormalRV.Examples.MixedSystemCalls.AutomaticInterfacesMixed
import FormalRV.QParamSpecSys.LowerBounds.MachineSensitivity

/-! Machine-sensitive certificates for the existing nested gadget/loop/syscall workload.
Work lower bounds quantify over machine timing, supply, and every admitted retiming of the
same lowered instructions. They include factory-internal work as well as explicit transfers.
The printed schedule is a separate admitted upper-bound witness, not a lower-bound premise.
-/
namespace FormalRV.Examples.MixedSystemCalls.MachineSensitivity
open FormalRV.System.SysProg QParamSpecSys MachineContract
open AutomaticComposition.Two
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

-- Re-read the actual text: stale imported source definitions cannot silently certify a changed file.
sys_def currentProgram from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
sys_contract_fields currentMachine "machine" from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
sys_contract_fields currentSpec "spec" from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
theorem current_source : currentProgram = program ∧ currentMachine = machineFields ∧
    currentSpec = specFields := ⟨rfl, rfl, rfl⟩

theorem instruction_counts : scheduled.countP ServiceWork.isGate1 = 4 ∧
    scheduled.countP ServiceWork.isGate2 = 8 ∧ scheduled.countP ServiceWork.isDecoder = 6 ∧
    scheduled.countP ServiceWork.isFactory = 2 := by
  rw [AutomaticComposition.Two.exact_source_order]
  decide +kernel

theorem internal_counts (axis : Axis) : ServiceWork.internal factories axis scheduled =
    (match axis with | .factories | .ancilla => 0 | _ => 2) := by
  rw [AutomaticComposition.Two.exact_source_order]
  cases axis <;> decide +kernel

theorem transfer_counts (axis : Axis) :
    (scheduled.map (transferUnits program.env axis)).sum =
      (match axis with | .classical => 18 | .routing => 16 | .ancilla => 10 | _ => 0) := by
  rw [AutomaticComposition.Two.exact_source_order]
  cases axis <;> decide +kernel

theorem supported : scheduled.all (VerifiedResources.supported program.env) = true :=
  by
    rw [AutomaticComposition.Two.exact_source_order]
    decide +kernel

theorem gate_work (P : SysParams) :
    ProgramResourceBounds.work P program.env factories .gates scheduled =
      4 * P.gate1qNs + 8 * P.gate2qNs + 2 * P.magicLatencyNs := by
  rw [ServiceWork.gates, instruction_counts.1, instruction_counts.2.1, internal_counts]

theorem decoder_work (P : SysParams) :
    ProgramResourceBounds.work P program.env factories .decoders scheduled =
      6 * P.decoderLatencyNs + 2 * P.magicLatencyNs := by
  have input : ServiceWork.decoderInputs program.env scheduled = 0 := by
    rw [AutomaticComposition.Two.exact_source_order]
    decide +kernel
  rw [ServiceWork.decoders P program.env factories scheduled supported,
    input, Nat.add_zero, instruction_counts.2.2.1, internal_counts]

theorem factory_work (P : SysParams) :
    ProgramResourceBounds.work P program.env factories .factories scheduled =
      2 * P.magicLatencyNs := by
  rw [ServiceWork.factories P program.env factories scheduled supported, instruction_counts.2.2.2]

/-- Six simultaneous lower bounds for arbitrary admitted schedules on arbitrary machines.
Multiplication avoids division-by-zero conventions; positive work excludes zero capacity.
The bandwidth units are bits/us and qubits/us, hence the factor 1000 for nanoseconds. -/
theorem all_service_lower_bounds {P : SysParams} {S : Supply} {body : SysProg}
    (candidate : VerifiedResources.Certificate P program.env S factories 2 body)
    (same : ProgramResourceBounds.SameInstructions scheduled candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ traceWindows P program.env candidate.ops, window.2.1 ≤ finish) :
    4 * P.gate1qNs + 8 * P.gate2qNs + 2 * P.magicLatencyNs ≤ S.gates * finish ∧
    6 * P.decoderLatencyNs + 2 * P.magicLatencyNs ≤ S.decoders * finish ∧
    2 * P.magicLatencyNs ≤ S.factories * finish ∧
    18000 + 2 * P.magicLatencyNs ≤ S.classicalBitsPerUs * finish ∧
    16000 + 2 * P.magicLatencyNs ≤ S.routedQubitsPerUs * finish ∧
    10000 ≤ S.ancillaQubitsPerUs * finish := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [gate_work, capacity] using
      ProgramResourceBounds.every_schedule_work_floor scheduled candidate same .gates finish ends
  · simpa only [decoder_work, capacity] using
      ProgramResourceBounds.every_schedule_work_floor scheduled candidate same .decoders finish ends
  · simpa only [factory_work, capacity] using
      ProgramResourceBounds.every_schedule_work_floor scheduled candidate same .factories finish ends
  · simpa only [transfer_counts, internal_counts, capacity] using
      ServiceWork.every_schedule_transfer_with_internal scheduled candidate same .classical finish ends
  · simpa only [transfer_counts, internal_counts, capacity] using
      ServiceWork.every_schedule_transfer_with_internal scheduled candidate same .routing finish ends
  · simpa [transfer_counts, internal_counts, capacity] using
      ServiceWork.every_schedule_transfer_with_internal scheduled candidate same .ancilla finish ends

/-- Numerical consequence at the machine point in the actual file, for every admitted retiming. -/
theorem concrete_lower_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions scheduled candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ traceWindows timing program.env candidate.ops, window.2.1 ≤ finish) :
    11000 ≤ finish := by
  have lower := (all_service_lower_bounds candidate same finish ends).2.1
  change 6 * 2000 + 2 * 5000 ≤ 2 * finish at lower
  omega

/-- Every latency occurs in this workload, including operations without a slot-count charge. -/
theorem all_latency_lower_bounds {P : SysParams} {candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions scheduled candidate) (finish : Nat)
    (ends : ∀ window ∈ traceWindows P program.env candidate, window.2.1 ≤ finish) :
    P.gate1qNs ≤ finish ∧ P.gate2qNs ≤ finish ∧ P.measureNs ≤ finish ∧
    P.resetNs ≤ finish ∧ P.routeLatencyNs ≤ finish ∧ P.decoderLatencyNs ≤ finish ∧
    P.magicLatencyNs ≤ finish ∧ P.frameUpdateNs ≤ finish := by
  have bound (test : SysOp → Bool) (latency : Nat) (occurs : scheduled.any test = true)
      (duration : ∀ op, test op = true → opHoldNsAt P program.env op.kind = latency) :
      latency ≤ finish := by
    obtain ⟨op, member, foundOp⟩ := List.any_eq_true.mp occurs
    rw [← duration op foundOp]
    exact ProgramResourceBounds.every_schedule_operation_floor same finish ends op member
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply bound (fun op ↦ match op.kind with | .gate1q _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .gate2q _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .measure _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .requestAncilla _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .route => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .decodeSyndrome _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .requestMagic _ => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]
  · apply bound (fun op ↦ match op.kind with | .pauliFrameUpdate => true | _ => false)
    · rw [AutomaticComposition.Two.exact_source_order]
      decide +kernel
    · intro op found
      cases kind : op.kind <;> simp only [kind, Bool.false_eq_true] at found
      all_goals simp only [opHoldNsAt, opHoldNs]

/-- Exact flattened service requirements; the opaque call profiles may reserve more.
In particular their classical reservation is 40, versus an actual trace peak of 21. -/
theorem exact_requirements : requiredSupply timing program.env 6 scheduled
    (VerifiedResources.factoryDemand factories) = ⟨6, 1, 2, 2, 21, 4, 2⟩ := by
  rw [AutomaticComposition.Two.exact_source_order]
  decide +kernel

/-- No alternate producer of a certificate can evade a service peak of this timed trace. -/
theorem fixed_schedule_service_requirements {S : Supply} {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env S factories 2 body)
    (same : candidate.ops.Perm scheduled) :
    1 ≤ S.factories ∧ 2 ≤ S.gates ∧ 2 ≤ S.decoders ∧
    21 ≤ S.classicalBitsPerUs ∧ 4 ≤ S.routedQubitsPerUs ∧ 2 ≤ S.ancillaQubitsPerUs := by
  have required (axis : Axis) :=
    QParamSpecSys.MachineSensitivity.requirement_necessary scheduled candidate same axis
  have known (axis : Axis) : capacity (⟨6, 1, 2, 2, 21, 4, 2⟩ : Supply) axis ≤ capacity S axis := by
    rw [← exact_requirements, required_capacity (extra := VerifiedResources.factoryDemand factories)]
    exact required axis
  exact ⟨known .factories, known .gates, known .decoders,
    known .classical, known .routing, known .ancilla⟩

/-- The supplied qubit peak is tied to the physical ledger, not a freely chosen argument. -/
theorem fixed_schedule_qubit_requirement {S : Supply}
    (candidate : VerifiedResources.Certificate timing program.env S factories 2
      (Materialize.asProgram scheduled)) : 6 ≤ S.qubits := by
  have trace := candidate.exactTrace
  rw [Materialize.flatten_asProgram] at trace
  have same : candidate.ops = scheduled := (Option.some.inj trace).symm
  have measured : (Lifetimes.run timing program.env scheduled
      (Lifetimes.initial (VerifiedResources.dataInputs 2))).map Lifetimes.Ledger.peak = some 6 :=
    by
    rw [AutomaticComposition.Two.exact_source_order]
    decide +kernel
  rw [← same, candidate.lifetime] at measured
  have peak : candidate.ledger.peak = 6 := Option.some.inj measured
  have fits := check_qubit_bound timing program.env S candidate.ledger.peak candidate.ops
    candidate.capacity
  simpa only [peak] using fits

def capacityChanges : List Supply :=
  [{supply with qubits := 5}, {supply with factories := 0}, {supply with gates := 1},
   {supply with decoders := 1}, {supply with classicalBitsPerUs := 20},
   {supply with routedQubitsPerUs := 3}, {supply with ancillaQubitsPerUs := 1}]

theorem capacity_controls : capacityChanges.all (fun changed ↦
    !(MachineContract.check timing program.env changed 6 scheduled
      (VerifiedResources.factoryDemand factories))) = true := by
  rw [AutomaticComposition.Two.exact_source_order]
  decide +kernel

def latencyChanges : List SysParams :=
  [{timing with gate1qNs := 101}, {timing with gate2qNs := 201},
   {timing with measureNs := 1001}, {timing with resetNs := 1001},
   {timing with routeLatencyNs := 1001}, {timing with decoderLatencyNs := 2001},
   {timing with magicLatencyNs := 5001}, {timing with frameUpdateNs := 51}]

/-- Actual lifetime/protocol/capacity admission rejects all eight latency perturbations.
No header comparison is used in this control. -/
theorem latency_controls : latencyChanges.all (fun changed ↦
    (VerifiedResources.certify changed program.env supply factories 2
      (Materialize.asProgram scheduled)).isNone) = true := by
  rw [AutomaticComposition.Two.exact_source_order]
  decide +kernel

/-- A positive witness rules out vacuity of the sensitivity controls. -/
theorem admitted_upper_bound : ∃ result : VerifiedResources.Certificate timing program.env supply
    factories 2 (Materialize.asProgram scheduled), result.ledger.peak ≤ 6 ∧
      result.ops = scheduled ∧ TextResourceAudit.completionNs timing program.env result.ops = 23800 := by
  obtain ⟨result, peak⟩ := AutomaticInterfacesMixed.Two.resources
  have trace := result.exactTrace
  rw [Materialize.flatten_asProgram] at trace
  have same : result.ops = scheduled := (Option.some.inj trace).symm
  exact ⟨result, peak, same, by rw [same]; exact AutomaticComposition.Two.concrete_completion⟩

#verify_clean current_source
#verify_clean instruction_counts
#verify_clean internal_counts
#verify_clean transfer_counts
#verify_clean gate_work
#verify_clean decoder_work
#verify_clean factory_work
#verify_clean concrete_lower_bound
#verify_clean all_service_lower_bounds
#verify_clean all_latency_lower_bounds
#verify_clean fixed_schedule_service_requirements
#verify_clean fixed_schedule_qubit_requirement
#verify_clean exact_requirements
#verify_clean capacity_controls
#verify_clean latency_controls
#verify_clean admitted_upper_bound
end FormalRV.Examples.MixedSystemCalls.MachineSensitivity
