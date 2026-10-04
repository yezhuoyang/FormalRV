import FormalRV.Examples.GE2021Readout.CallerMemoryPhases
import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! Compose all caller phases through their resource interfaces. The common assembly rule
derives stable ordering and rebases call IDs; no extraction body or execution state is expanded. -/
namespace FormalRV.Examples.GE2021Readout.CallerMemoryExecution
open FormalRV.System.SysProg QParamSpecSys Materialize
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly CallerMemoryPhases
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def phase (i : Nat) : Nat → List CallMemory.Action
  | 0 => preparation i
  | 1 => active i
  | 2 => maintenance i (CallerMaintenanceGeometry.first i) 0
  | 3 => maintenance i (CallerMaintenanceGeometry.second i) (CallerMaintenanceGeometry.secondSlot i)
  | _ => finalization i

def ports (i k : Nat) := if k = 0 ∨ 5 ≤ k then CallerPrefixInstances.resident
  else CallerPrefixInstances.outputs i

def time (i : Nat) : Nat → Nat
  | 0 => ReadoutServices.epoch i
  | 1 => ReadoutServices.epoch i+267840
  | 2 => ReadoutServices.epoch i+9820440
  | 3 => CallerMaintenanceGeometry.start i (CallerMaintenanceGeometry.secondSlot i)
  | 4 => CallerMaintenanceGeometry.finish i
  | _ => ReadoutServices.epoch i+38929315

theorem ordered (i : Nat) (legal : i < 3) : Monotone (time i) := by
  apply monotone_nat_of_le_succ
  intro k
  rcases k with _ | (_ | (_ | (_ | (_ | k))))
  all_goals interval_cases i <;> simp [time, CallerMaintenanceGeometry.start,
    CallerMaintenanceGeometry.finish, CallerMaintenanceGeometry.secondSlot, ReadoutServices.epoch]

theorem room (i k : Nat) (legal : i < 3) : (ports i k).length ≤ 2871 := by
  unfold ports
  split
  · simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs]
  · rw [CallerMemoryPhases.ports i legal, ExtractionLoopMemory.input_count]
    decide

theorem cleanup_before_next (i : Nat) (legal : i < 3) :
    CallerFinalizationGeometry.endAt i ≤ ReadoutServices.epoch i+38929315 := by
  interval_cases i <;> decide +kernel

theorem first_start (i : Nat) : CallerMaintenanceGeometry.start i 0 =
    ReadoutServices.epoch i+9820440 :=
  congrArg (fun t ↦ t+9820440)
    ((congrArg (ReadoutServices.epoch i+·) (Nat.zero_mul 9660600)).trans
      (Nat.add_zero (ReadoutServices.epoch i)))

theorem local_rule (i k : Nat) (legal : i < 3) (stage : k < 5) :
    Rule Input.timing Input.program.env (CallMemory.events Input.program.env (phase i k))
      (ports i k) (ports i (k+1)) (time i k) (time i (k+1)) 2871 := by
  have geometry := CallerMaintenanceGeometry.order i legal
  interval_cases k
  · simpa only [phase, ports, time, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff,
      or_false, or_true, true_or, false_or, if_true, if_false] using
      (fun before incoming healthy ↦ CallerMemoryPhases.prepare i legal (before := before) incoming healthy)
  · simpa only [phase, ports, time, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff,
      or_false, or_true, true_or, false_or, if_true, if_false] using
      (fun before incoming healthy ↦ active_run i legal (before := before) incoming healthy)
  · intro before incoming healthy
    have entry : Boundary (CallerPrefixInstances.outputs i)
        (CallerMaintenanceGeometry.start i 0) 2871 before := by
      rw [first_start]
      exact incoming
    obtain ⟨after, ran, ready, coherent⟩ := maintenance_run i (CallerMaintenanceGeometry.first i)
      0 legal geometry.1 (before := before) entry healthy
    exact ⟨after, ran, ready.later geometry.2.2.2.1, coherent⟩
  · intro before incoming healthy
    obtain ⟨after, ran, ready, coherent⟩ := maintenance_run i (CallerMaintenanceGeometry.second i)
      (CallerMaintenanceGeometry.secondSlot i) legal geometry.2.1
      (before := before) incoming healthy
    have final : Boundary (CallerPrefixInstances.outputs i)
        (CallerMaintenanceGeometry.finish i) 2871 after := geometry.2.2.2.2 ▸ ready
    exact ⟨after, ran, final, coherent⟩
  · intro before incoming healthy
    obtain ⟨after, ran, ready, coherent⟩ := CallerMemoryPhases.cleanup i legal
      (before := before) incoming healthy
    exact ⟨after, ran, ready.later (cleanup_before_next i legal), coherent⟩

def actions (i : Nat) := CallMemoryIterations.actions (phase i) 5

theorem from_caller (i : Nat) (legal : i < 3) :
    Rule Input.timing Input.program.env (CallMemory.events Input.program.env (actions i))
      CallerPrefixInstances.resident CallerPrefixInstances.resident
      (ReadoutServices.epoch i) (ReadoutServices.epoch i+38929315) 2871 := by
  have result := CallMemoryRuleAssembly.iterations (phase i) (ports i) (time i) 2871 5
    (ordered i legal) (fun k _ ↦ room i k legal) (fun k stage ↦ local_rule i k legal stage)
  simpa only [ports, time, Nat.reduceLeDiff, Nat.reduceEqDiff,
    or_true, true_or, if_true] using result

#verify_clean ordered
#verify_clean room
#verify_clean cleanup_before_next
#verify_clean first_start
#verify_clean local_rule
#verify_clean from_caller
end FormalRV.Examples.GE2021Readout.CallerMemoryExecution
