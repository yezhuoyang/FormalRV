import FormalRV.Compile.System.Physical.SystemGuardAssembly
import FormalRV.Examples.GuardEmpty.Certificate
import FormalRV.Examples.GuardOverlap.Certificate

/-! Automatic boundary assembly on actual R2 outputs and on two deliberately reordered
schedules. All retained source groups and every reached transfer are checked. Resource
admission remains the same canonical per-path certificate used by the original examples. -/
namespace FormalRV.Examples.GuardAssembly.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Empty
open GuardEmpty.Certificate
theorem inferred : (SystemGuardAssembly.assemble SlowTaken.timing input.env 0 none
    selectors boundary).isSome = true := by decide +kernel
theorem empty_inferred : (SystemGuardAssembly.assemble SlowTaken.timing (env 0) 0 none
    selectors boundary).isSome = true := by decide +kernel
theorem one_inferred : (SystemGuardAssembly.assemble SlowTaken.timing (env 1) 0 none
    selectors boundary).isSome = true := by decide +kernel
end Empty

namespace Overlap
open GuardOverlap.Certificate
theorem inferred : (SystemGuardAssembly.assemble SlowTaken.timing input.env 0 none
    selectors boundary).isSome = true := by decide +kernel
end Overlap

sys_def input from "FormalRV/Examples/GuardAssembly/reordered_slow.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardAssembly/reordered_slow.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GuardAssembly/reordered_slow.sysprog"

namespace SlowTaken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardAssembly/reordered_slow_taken.sysprog"
end SlowTaken
namespace SlowSkipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardAssembly/reordered_slow_skipped.sysprog"
end SlowSkipped
namespace FastTaken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardAssembly/reordered_fast_taken.sysprog"
end FastTaken
namespace FastSkipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardAssembly/reordered_fast_skipped.sysprog"
end FastSkipped

sys_def fastInput from "FormalRV/Examples/GuardAssembly/reordered_fast.sysprog"

def boundary : SysProg := match input.body with
  | .seq _ (.seq _ (.seq _ (.seq _ rest))) => rest
  | _ => .skip

abbrev selectors := GuardEmpty.Certificate.selectors
abbrev arena := GuardEmpty.Certificate.arena

theorem inferred : (SystemGuardAssembly.assemble SlowTaken.timing input.env 0 none
    selectors boundary).isSome = true := by decide +kernel

theorem fast_inferred : (SystemGuardAssembly.assemble FastTaken.timing fastInput.env 0 none
    selectors (match fastInput.body with
      | .seq _ (.seq _ (.seq _ (.seq _ rest))) => rest
      | _ => .skip)).isSome = true := by decide +kernel

theorem hand_resources :
    TextResourceAudit.ScheduledMatches SlowTaken.certificate 3 8700 ∧
    TextResourceAudit.ScheduledMatches SlowSkipped.certificate 3 6700 ∧
    TextResourceAudit.ScheduledMatches FastTaken.certificate 3 7700 ∧
    TextResourceAudit.ScheduledMatches FastSkipped.certificate 3 5700 := by decide +kernel

theorem bandwidth_sensitive :
    MachineContract.check SlowTaken.timing input.env
      {SlowTaken.supply with classicalBitsPerUs := 2} 3 SlowTaken.ops = true ∧
    MachineContract.check SlowTaken.timing input.env
      {SlowTaken.supply with classicalBitsPerUs := 1} 3 SlowTaken.ops = false ∧
    MachineContract.check FastTaken.timing fastInput.env
      {FastTaken.supply with classicalBitsPerUs := 4} 3 FastTaken.ops = true ∧
    MachineContract.check FastTaken.timing fastInput.env
      {FastTaken.supply with classicalBitsPerUs := 3} 3 FastTaken.ops = false := by decide +kernel

def largerRaw : List SysOp := (Materialize.materialize 4096 [("n", 2)] []
  SlowSkipped.program.body).get (by decide +kernel)

def largerSchedule :=
  (IndexedSchedule.read input.env largerRaw [0, 1, 2, 3, 5, 4]).get (by decide +kernel)

theorem backward_overlap_refused :
    ScheduledResources.preservesNamedOrder input.env largerRaw largerSchedule = false := by
  decide +kernel

def plan : SystemGuardAssembly.Plan SlowTaken.timing input.env 0 none selectors boundary :=
  (SystemGuardAssembly.assemble SlowTaken.timing input.env 0 none selectors boundary).get inferred

theorem original_source (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ))
    (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls input.env 0 boundary state =
      if SystemSelectors.observed state.records [[(.c, 0)], [(.c, 1)]] then
        run (SystemPhysicalInstrument.leaf arena) calls input.env 0 plan.view.body state
      else .ok [state] :=
  SystemGuardAssembly.execution arena (by decide +kernel) SlowTaken.timing input.env 0 none
    selectors boundary plan.view plan.assembled plan.accepted _ (by rfl) calls state

theorem exact_traffic_and_fence :
    SystemGuardAssembly.traffic plan.view.events = [(.c, 0), (.c, 1)] ∧
    plan.view.events.map Event.start = [5200, 5000] ∧
    SystemGuardAssembly.finish SlowTaken.timing plan.view.events = 6700 := by decide +kernel

theorem missing_or_early_refused :
    SystemGuardAssembly.check SlowTaken.timing input.env 0 none selectors
      {plan.view with events := plan.view.events.drop 1} = false ∧
    SystemGuardAssembly.check SlowTaken.timing input.env 0 none selectors
      {plan.view with body := .op {GuardEmpty.Certificate.childOp with
        startAt := ⟨.lit 6699, .ns⟩}} = false ∧
    SystemGuardAssembly.check {SlowTaken.timing with frameUpdateNs := 1501} input.env 0
      none selectors plan.view = false := by decide +kernel

theorem side_effects_refused :
    SystemGuardAssembly.prefixCheck input.env 0 (.op GuardEmpty.Certificate.childOp) = false ∧
    SystemGuardAssembly.prefixCheck input.env 0 (.guard [] .skip) = false ∧
    SystemGuardAssembly.prefixCheck input.env 0 (.call "unknown" [] ⟨.lit 0, .ns⟩) = false := by
  decide +kernel

theorem captured_selector_refused : SystemGuardAssembly.prefixCheck input.env 0
    (.forRange "n" (.lit 0) (.lit 1) ⟨.lit 0, .ns⟩
      (.op (SystemGuardRead.operation [GuardEmpty.Certificate.dynamic] ⟨.lit 5200, .ns⟩))) =
      false := by decide +kernel

def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def raw : List SysOp := SystemWrapperScope.leaves input.body
def initialEvents : List Event := (raw.take 4).map (fun op ↦ ⟨input.env, 0, op⟩)
def child : SysOp := {GuardEmpty.Certificate.childOp with startAt := ⟨.lit 6700, .ns⟩}
def skippedEvents : List Event := initialEvents ++ plan.view.events
def takenEvents : List Event := skippedEvents ++ [⟨input.env, 0, child⟩]

theorem input_shape : input.body =
    (raw.take 4).foldr (fun op rest ↦ .seq (.op op) rest) boundary := rfl

theorem source_paths (events : List Event) : paths noCalls input.env 0 input.body events ↔
    events = skippedEvents ∨ events = takenEvents := by
  rw [input_shape, SystemGuardTransfers.paths_ops]
  simp only [plan.paths noCalls]
  change (∃ tail, (∃ rest, (rest = [] ∨ rest = [⟨input.env, 0, child⟩]) ∧
    tail = plan.view.events ++ rest) ∧ events = initialEvents ++ tail) ↔ _
  constructor
  · rintro ⟨tail, ⟨rest, chosen, rfl⟩, rfl⟩
    rcases chosen with rfl | rfl
    · exact Or.inl (by simp [skippedEvents])
    · exact Or.inr (List.append_assoc _ _ _).symm
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨[], Or.inl rfl, (List.append_nil _).symm⟩, rfl⟩
    · exact ⟨_, ⟨_, Or.inr rfl, rfl⟩, List.append_assoc _ _ _⟩

theorem skipped_reifies : Reifies skippedEvents SlowSkipped.raw := by
  change Reifies (initialEvents ++
    [⟨SystemInstrument.bind input.env "rv_guard_read_present" 0, 0,
      SystemGuardRead.operation [GuardEmpty.Certificate.dynamic] ⟨.lit 5200, .ns⟩⟩,
      ⟨input.env, 0, GuardEmpty.Certificate.fixed⟩])
    (((raw.take 4).map (Materialize.instantiateOp [("n", 1)] 0)) ++
      [Materialize.instantiateOp [("rv_guard_read_present", 0), ("n", 1)] 0
        (SystemGuardRead.operation [GuardEmpty.Certificate.dynamic] ⟨.lit 5200, .ns⟩),
        GuardEmpty.Certificate.fixed])
  apply reifies_append
  · exact reifies_map [("n", 1)] 0 (raw.take 4) (by decide +kernel)
  · have scopeEqual : SystemInstrument.bind input.env "rv_guard_read_present" 0 =
        Materialize.envOf [("rv_guard_read_present", 0), ("n", 1)] :=
      (SystemWrapperScope.environment "rv_guard_read_present" 0 [("n", 1)]).symm
    rw [scopeEqual]
    exact .cons (by decide +kernel) (.cons (bindings := [("n", 1)]) (by decide +kernel) .nil)

theorem taken_reifies : Reifies takenEvents SlowTaken.raw := by
  change Reifies (skippedEvents ++ [⟨input.env, 0, child⟩]) (SlowSkipped.raw ++ [child])
  exact reifies_append skipped_reifies (.cons (bindings := [("n", 1)]) (by decide +kernel) .nil)

theorem path_bound (events : List Event) (permitted : paths noCalls input.env 0 input.body events) :
    ∃ ops, Reifies events ops ∧ ∃ schedule : IndexedSchedule.Witness input.env ops,
      ScheduledResources.preservesNamedOrder input.env ops schedule = true ∧
      ∃ certificate : VerifiedResources.Certificate SlowTaken.timing input.env SlowTaken.supply [] 3
        (Materialize.asProgram (IndexedSchedule.select ops schedule.order)),
        certificate.ledger.peak ≤ 3 ∧ TextResourceAudit.completionNs SlowTaken.timing input.env
          (IndexedSchedule.select ops schedule.order) ≤ 8700 := by
  rcases (source_paths events).mp permitted with rfl | rfl
  · exact ⟨SlowSkipped.raw, skipped_reifies, SlowSkipped.schedule,
      SlowSkipped.execution.orderPreserved, SlowSkipped.execution.region,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨SlowTaken.raw, taken_reifies, SlowTaken.schedule,
      SlowTaken.execution.orderPreserved, SlowTaken.execution.region,
      by decide +kernel, by decide +kernel⟩

theorem complete_program (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields input SlowTaken.timing SlowTaken.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨3, 8700⟩ ∧
    ∃ outputs : List (State (Matrix (Fin 8) (Fin 8) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0 input.env 0 input.body
        (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ schedule : IndexedSchedule.Witness input.env ops,
        ScheduledResources.preservesNamedOrder input.env ops schedule = true ∧
        ∃ certificate : VerifiedResources.Certificate SlowTaken.timing input.env
          SlowTaken.supply [] 3 (Materialize.asProgram (IndexedSchedule.select ops schedule.order)),
          certificate.ledger.peak ≤ 3 ∧ TextResourceAudit.completionNs SlowTaken.timing input.env
            (IndexedSchedule.select ops schedule.order) ≤ 8700 := by
  have succeeds : SystemInstrumentSequence.Succeeds
      (execute (SystemPhysicalInstrument.leaf arena) [] [] 0 input.env 0 input.body) := by
    apply SystemInstrumentSuccess.execute_checked _ [] [] 0
      (fun env _ op ↦ (SystemPhysicalInstrument.read env arena op).isSome) (fun _ _ _ ↦ false)
    · exact SystemPhysicalSuccess.leaf_succeeds arena
    · intro _ _ _ impossible; cases impossible
    · decide +kernel
  obtain ⟨physical, success⟩ := succeeds state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf arena)
    [] [] 0 input.env 0 input.body (attach [] state) physical success
  refine ⟨by decide +kernel, by decide +kernel, outputs, traced, ?_⟩
  intro next member
  exact path_bound _ (actual_path (SystemPhysicalInstrument.leaf arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    input.env 0 input.body state outputs traced next member)

#verify_clean Empty.inferred
#verify_clean Empty.empty_inferred
#verify_clean Empty.one_inferred
#verify_clean Overlap.inferred
#verify_clean inferred
#verify_clean fast_inferred
#verify_clean hand_resources
#verify_clean bandwidth_sensitive
#verify_clean backward_overlap_refused
#verify_clean original_source
#verify_clean exact_traffic_and_fence
#verify_clean missing_or_early_refused
#verify_clean side_effects_refused
#verify_clean captured_selector_refused
#verify_clean input_shape
#verify_clean source_paths
#verify_clean skipped_reifies
#verify_clean taken_reifies
#verify_clean path_bound
#verify_clean complete_program

end FormalRV.Examples.GuardAssembly.Certificate
