import FormalRV.Examples.GuardedInstrument.ParallelCalls
import FormalRV.QParamSpecSys.Instrument.SystemGuardLocality

/-! Exact quantum/control equivalence of the parsed opaque-call source and its interleaved
physical text. The only nontrivial swap moves a c[0]-guarded H on data[0] past measurement of
data[1] into c[1]. This theorem retains all outcomes and arbitrary input records/matrices. -/
namespace FormalRV.Examples.GuardedInstrument.ParallelQuantum
open FormalRV.QParamSpecSys FormalRV.Compile FormalRV.Framework FormalRV.PauliRotation
open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg
open SystemGuardCommutation SystemGuardLocality SystemInstrumentSequence ParallelCalls
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def scheduledSource from "FormalRV/Examples/GuardedInstrument/parallel_inlined.sysprog"
sys_contract_fields scheduledMachine "machine" from
  "FormalRV/Examples/GuardedInstrument/parallel_inlined.sysprog"
sys_contract_fields scheduledSpec "spec" from
  "FormalRV/Examples/GuardedInstrument/parallel_inlined.sysprog"

abbrev Density := Matrix (Fin 4) (Fin 4) ℂ

noncomputable def observable (right : Bool) : Density := axisMat 2 [⟨port right, .z⟩]
noncomputable def gateMatrix (right : Bool) : Density :=
  pad_u 2 (2 - port right - 1) (SignedEncoderPrimitives.gate .h)
noncomputable def measurement (right : Bool) : Step Density :=
  SystemInstrumentQuantum.measure (observable right) .c (port right)
noncomputable def gateStep (right : Bool) : Step Density :=
  SystemInstrumentQuantum.unitary (gateMatrix right)
def predicate (right : Bool) (state : State Density) : Bool :=
  SystemInstrument.selected (Materialize.envOf [("q", port right)]) measured.writes state.records
noncomputable def conditionalGate (right : Bool) : Step Density :=
  guarded (predicate right) (gateStep right)
noncomputable def probe (right : Bool) : Step Density :=
  fun state ↦ follow (measurement right state) (conditionalGate right)

theorem measurement_succeeds (right : Bool) : Succeeds (measurement right) :=
  fun _ ↦ ⟨_, rfl⟩

theorem gate_succeeds (right : Bool) : Succeeds (conditionalGate right) :=
  guarded_succeeds _ _ (fun _ ↦ ⟨_, rfl⟩)

theorem callee_model (right : Bool) :
    ParallelCalls.callee (SystemPhysicalInstrument.leaf GuardRead.arena) right = probe right := by
  cases right with
  | false =>
    funext state
    change follow (measurement false state)
      (fun next ↦ follow (pureStep next)
        (fun after ↦ follow (pureStep after) (conditionalGate false))) = _
    simp only [pure_before]
    rfl
  | true =>
    funext state
    change follow (measurement true state)
      (fun next ↦ follow (pureStep next)
        (fun after ↦ follow (pureStep after) (conditionalGate true))) = _
    simp only [pure_before]
    rfl

theorem source_model (state : State Density) :
    SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena)
      source.gadgets [] 1 source.env 0 source.body state =
      follow (probe false state) (probe true) := by
  rw [source_execution, callee_model false, callee_model true]

theorem scheduled_model (state : State Density) :
    SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena)
      scheduledSource.gadgets [] 0 scheduledSource.env 0 scheduledSource.body state =
      follow (measurement false state) (fun middle ↦ follow (measurement true middle)
        (fun after ↦ follow (conditionalGate false after) (conditionalGate true))) := by
  change follow (measurement false state) (fun middle ↦ follow (measurement true middle)
    (fun s ↦ follow (pureStep s) (fun s ↦ follow (pureStep s)
      (fun s ↦ follow (pureStep s) (fun s ↦ follow (conditionalGate false s)
        (fun s ↦ follow (pureStep s) (conditionalGate true))))))) = _
  simp only [pure_before]

theorem matrix_separation : Commute (observable true) (gateMatrix false) := by
  change Commute (axisMat 2 [⟨1, .z⟩])
    (pad_u 2 1 (SignedEncoderPrimitives.gate .h))
  have axisEq : axisMat 2 [⟨1, .z⟩] = pad_u 2 0 (CanonicalInjectionAxes.localAxis .z) :=
    CanonicalInjectionAxes.axis 2 ⟨1, by decide +kernel⟩ .z
  rw [axisEq]
  exact pad_u_disjoint_comm' 2 0 1 _ _ (by decide +kernel)

theorem guard_stable_across_measurement : Stable (predicate false) (measurement true) := by
  apply selector_stable (Materialize.envOf [("q", port false)]) measured.writes
  exact measurement_preserves _ (observable true) (.c, 1) (by decide +kernel)

theorem guarded_gate_measurement_swap (state : State Density) :
    follow (conditionalGate false state) (measurement true) =
      follow (measurement true state) (conditionalGate false) := by
  apply guard_left_exact (predicate false) (gateStep false) (measurement true)
    guard_stable_across_measurement
  intro input
  exact unitary_measure_exact (width := 2) (gateMatrix false) (observable true)
    (SignedPauliMatrix.opsMat_hermitian _ _) matrix_separation .c 1 input

/-- This is equality of the actual executor results, including exact branch order and records.
No selected path, reduced quantum state, resource checker, or external audit is a premise. -/
theorem execution_equal (state : State Density) :
    SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena)
      source.gadgets [] 1 source.env 0 source.body state =
    SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena)
      scheduledSource.gadgets [] 0 scheduledSource.env 0 scheduledSource.body state := by
  rw [source_model, scheduled_model]
  change follow (follow (measurement false state) (conditionalGate false)) (probe true) = _
  rw [follow_assoc _ _ _ (gate_succeeds false)]
  congr 1
  funext middle
  change follow (conditionalGate false middle)
    (fun s ↦ follow (measurement true s) (conditionalGate true)) = _
  rw [← follow_assoc _ _ _ (measurement_succeeds true), guarded_gate_measurement_swap,
    follow_assoc _ _ _ (gate_succeeds false)]

theorem authored_scheduled_machine :
    AuthoredResourceSpec.machineBinds scheduledMachine scheduledSource timing supply = true ∧
    AuthoredResourceSpec.readBudget scheduledSpec = some ⟨2, 2400⟩ := by decide +kernel

def specialize (right : Bool) := Materialize.instantiateOp [("q", port right)] 0
def inlinedOps (a b : Bool) : List SysOp :=
  [specialize false measured, specialize true measured, specialize false decoded,
   specialize true decoded, specialize false frame] ++
    (if a then [specialize false ParallelCalls.pulse] else []) ++ [specialize true frame] ++
    (if b then [specialize true ParallelCalls.pulse] else [])
def inlinedEvents (a b : Bool) : List SystemInstrumentTrace.Event :=
  (inlinedOps a b).map (fun op ↦ ⟨ParallelCalls.env, 0, op⟩)

theorem scheduled_shape : scheduledSource.body =
    .seq (.op (specialize false measured)) (.seq (.op (specialize true measured))
      (.seq (.op (specialize false decoded)) (.seq (.op (specialize true decoded))
        (.seq (.op (specialize false frame))
          (.seq (.guard (specialize false frame).reads (.op (specialize false ParallelCalls.pulse)))
            (.seq (.op (specialize true frame))
              (.guard (specialize true frame).reads
                (.op (specialize true ParallelCalls.pulse))))))))) := rfl

theorem scheduled_paths (events : List SystemInstrumentTrace.Event)
    (allowed : SystemInstrumentPaths.paths BranchResources.noCalls scheduledSource.env 0
      scheduledSource.body events) : ∃ a b : Bool, events = inlinedEvents a b := by
  rw [scheduled_shape] at allowed
  rcases allowed with ⟨_, _, rfl, allowed, rfl⟩
  rcases allowed with ⟨_, _, rfl, allowed, rfl⟩
  rcases allowed with ⟨_, _, rfl, allowed, rfl⟩
  rcases allowed with ⟨_, _, rfl, allowed, rfl⟩
  rcases allowed with ⟨_, _, rfl, allowed, rfl⟩
  rcases allowed with ⟨_, _, (rfl | rfl), ⟨_, _, rfl, (rfl | rfl), rfl⟩, rfl⟩
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

theorem inlined_reifies (a b : Bool) :
    SystemInstrumentPaths.Reifies (inlinedEvents a b) (inlinedOps a b) := by
  have canonical := SystemInstrumentPaths.reifies_map [] 0 (inlinedOps a b)
    (by cases a <;> cases b <;> decide +kernel)
  have same : (inlinedOps a b).map (Materialize.instantiateOp [] 0) = inlinedOps a b := by
    cases a <;> cases b <;> decide +kernel
  exact same ▸ canonical

def inlinedOrder (a b : Bool) : List Nat :=
  let frameId := if a then 6 else 5
  [0, 1, 2, 3, 4, frameId] ++ (if a then [5] else []) ++
    (if b then [frameId + 1] else [])
def inlinedSchedule (a b : Bool) : IndexedSchedule.Witness ParallelCalls.env (inlinedOps a b) :=
  (IndexedSchedule.read ParallelCalls.env (inlinedOps a b) (inlinedOrder a b)).get
    (by cases a <;> cases b <;> decide +kernel)

theorem identical_scheduled_operations (a b : Bool) :
    IndexedSchedule.select (inlinedOps a b) (inlinedSchedule a b).order = ordered a b := by
  cases a <;> cases b <;> decide +kernel

/-- Both parsed texts obtain their resource evidence from the same local gadget certificates.
This binds every opcode, field, timestamp and multiplicity of the inlined text to that proof. -/
theorem scheduled_resource_paths (events : List SystemInstrumentTrace.Event)
    (allowed : SystemInstrumentPaths.paths BranchResources.noCalls scheduledSource.env 0
      scheduledSource.body events) :
    ∃ raw : List SysOp, SystemInstrumentPaths.Reifies events raw ∧
      ∃ plan : IndexedSchedule.Witness ParallelCalls.env raw,
        ∃ certificate : VerifiedResources.Certificate timing ParallelCalls.env supply [] 2
          (Materialize.asProgram (IndexedSchedule.select raw plan.order)),
          certificate.ledger.peak ≤ 2 ∧
            TextResourceAudit.completionNs timing ParallelCalls.env
              (IndexedSchedule.select raw plan.order) ≤
              2400 := by
  obtain ⟨a, b, rfl⟩ := scheduled_paths events allowed
  refine ⟨inlinedOps a b, inlined_reifies a b, inlinedSchedule a b, ?_⟩
  rw [identical_scheduled_operations]
  exact certified a b

#verify_clean measurement_succeeds
#verify_clean gate_succeeds
#verify_clean callee_model
#verify_clean source_model
#verify_clean scheduled_model
#verify_clean matrix_separation
#verify_clean guard_stable_across_measurement
#verify_clean guarded_gate_measurement_swap
#verify_clean execution_equal
#verify_clean authored_scheduled_machine
#verify_clean scheduled_shape
#verify_clean scheduled_paths
#verify_clean inlined_reifies
#verify_clean inlinedSchedule
#verify_clean identical_scheduled_operations
#verify_clean scheduled_resource_paths
end FormalRV.Examples.GuardedInstrument.ParallelQuantum
