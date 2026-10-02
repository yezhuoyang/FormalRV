import FormalRV.Examples.EncoderPhase.AutomaticExecution

/-! A differently partitioned, hand-authored physical allocation schedule exercises automatic
boundary inference. All three requests overlap and exactly saturate 3 qubits/us preparation
bandwidth. The parsed listing has a new machine-bound certificate and the same live state. -/
namespace FormalRV.Examples.EncoderPhase.SplitAllocation

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemPhysicalInstrument PhysicalExecution

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/split_allocations.sysprog"

def env := program.env

set_option autoImplicit false

def plan := (SystemPreparationPlan.read env block ops).get (by decide +kernel)

theorem inferred_components : plan.prepared = [0, 1, 2] ∧
    plan.gates = LivePreparation.gates ∧ plan.initial.length = 3 ∧ plan.live.length = 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem initializes : SystemPreparationContract.Initializes plan := by
  exact SystemPreparationContract.initializes_checked plan (by decide +kernel)

theorem density_matches : SystemPreparationContract.density plan = LivePreparation.density := by
  simp only [SystemPreparationContract.density, SystemPreparationContract.vector,
    SystemPreparationPlan.Plan.operator, inferred_components.2.1]
  rfl

theorem live_correct (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram plan.live) state =
      .ok [{quantum := Matrix.trace state.quantum • LivePreparation.density,
            records := state.records}] := by
  rw [SystemPreparationContract.live_initialized plan initializes, density_matches]

theorem continuation_run (μ : ℂ) (state : DensityState (Fin 8))
    (live : state.quantum = μ • LivePreparation.density) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram plan.continuation) state =
      .ok [measuredState state .m 0 false (μ • FinalExecution.vacant),
        measuredState state .m 0 true 0] := by
  exact FinalExecution.suffix_run _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) μ state live

theorem listing_complete (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram ops) state = .ok (FinalExecution.output state) := by
  rw [SystemPreparationContract.run_initialized plan initializes, density_matches]
  rw [continuation_run (Matrix.trace state.quantum) _ rfl]
  rfl

theorem complete (state : DensityState (Fin 8)) :
    execute (leaf block) [] [] 0 env 0 program.body state = .ok (FinalExecution.output state) ∧
      TextResourceAudit.ScheduledMatches certificate 3 3100 := by
  have flat : Lifetimes.flatten program.body = some ops := by decide +kernel
  refine ⟨?_, by decide +kernel⟩
  change run (leaf block) (fun name _ _ _ ↦ .error (.callFuel name)) env 0 program.body state = _
  rw [SystemInstrumentFlatten.calls_irrelevant _ _
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) _ _ program.body ops flat,
    SystemInstrumentFlatten.run_flatten _ _ _ _ program.body ops flat (plan.leaves 0)]
  exact listing_complete state

#verify_clean inferred_components
#verify_clean initializes
#verify_clean density_matches
#verify_clean live_correct
#verify_clean continuation_run
#verify_clean listing_complete
#verify_clean complete

end FormalRV.Examples.EncoderPhase.SplitAllocation
