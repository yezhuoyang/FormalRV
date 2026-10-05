import FormalRV.Examples.EncoderPhase.FinalExecution
import FormalRV.Compile.System.Physical.SystemPreparationContract

/-! Complete execution with a reader-inferred live boundary. Neither the allocation count nor
the gate-prefix length is supplied by this proof. The entire parsed listing is retained, and
the existing local initialization, signed-state and readout contracts are reused. -/
namespace FormalRV.Examples.EncoderPhase.AutomaticExecution

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemPhysicalInstrument PhysicalExecution

theorem scans (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    (SystemPreparationPlan.read Automatic.env block ops).isSome := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide +kernel

def plan (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :=
  (SystemPreparationPlan.read Automatic.env block ops).get (scans ops member)

theorem read_exact (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    SystemPreparationPlan.read Automatic.env block ops = some (plan ops member) :=
  (Option.some_get _).symm

theorem components (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    (plan ops member).prepared = [0, 1, 2] ∧
      (plan ops member).gates = LivePreparation.gates := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem initializes (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    SystemPreparationContract.Initializes (plan ops member) := by
  apply SystemPreparationContract.initializes_checked
  rw [(components ops member).1]
  decide +kernel

theorem density_matches (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    SystemPreparationContract.density (plan ops member) = LivePreparation.density := by
  simp only [SystemPreparationContract.density, SystemPreparationContract.vector,
    SystemPreparationPlan.Plan.operator, (components ops member).2]
  rfl

theorem live_correct (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (plan ops member).live) state =
      .ok [{
        quantum := Matrix.trace state.quantum • LivePreparation.density
        records := state.records}] := by
  rw [SystemPreparationContract.live_initialized (plan ops member) (initializes ops member),
    density_matches]

theorem continuation_run (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (μ : ℂ) (state : DensityState (Fin 8)) (live : state.quantum = μ • LivePreparation.density) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (plan ops member).continuation) state =
      .ok [measuredState state .m 0 false (μ • FinalExecution.vacant),
        measuredState state .m 0 true 0] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    exact FinalExecution.suffix_run _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) μ state live

theorem listing_complete (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram ops) state = .ok (FinalExecution.output state) := by
  rw [SystemPreparationContract.run_initialized (plan ops member) (initializes ops member),
    density_matches]
  rw [continuation_run ops member (Matrix.trace state.quantum) _ rfl]
  rfl

theorem parsed_complete (program : SysProg) (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (flat : Lifetimes.flatten program = some ops) (state : DensityState (Fin 8)) :
    execute (leaf block) [] [] 0 Automatic.env 0 program state =
      .ok (FinalExecution.output state) := by
  change run (leaf block) (fun name _ _ _ ↦ .error (.callFuel name))
    Automatic.env 0 program state = _
  rw [SystemInstrumentFlatten.calls_irrelevant _ _
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) _ _ program ops flat,
    SystemInstrumentFlatten.run_flatten _ _ _ _ program ops flat ((plan ops member).leaves 0)]
  exact listing_complete ops member state

/-- Machine timing changes do not require another quantum proof or a manually chosen cut. -/
theorem all_programs_complete (state : DensityState (Fin 8)) :
    execute (leaf block) [] [] 0 Automatic.env 0 Baseline.program.body state =
        .ok (FinalExecution.output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowRoute.program.body state =
        .ok (FinalExecution.output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowDecode.program.body state =
        .ok (FinalExecution.output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowPrepare.program.body state =
        .ok (FinalExecution.output state) :=
  ⟨parsed_complete _ _ (by simp) FinalExecution.parsed_listings.1 state,
    parsed_complete _ _ (by simp) FinalExecution.parsed_listings.2.1 state,
    parsed_complete _ _ (by simp) FinalExecution.parsed_listings.2.2.1 state,
    parsed_complete _ _ (by simp) FinalExecution.parsed_listings.2.2.2 state⟩

#verify_clean scans
#verify_clean read_exact
#verify_clean components
#verify_clean initializes
#verify_clean density_matches
#verify_clean live_correct
#verify_clean continuation_run
#verify_clean listing_complete
#verify_clean parsed_complete
#verify_clean all_programs_complete

end FormalRV.Examples.EncoderPhase.AutomaticExecution
