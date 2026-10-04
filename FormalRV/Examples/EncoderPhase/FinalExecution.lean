import FormalRV.Examples.EncoderPhase.LivePreparation
import FormalRV.Compile.System.Physical.SystemReadoutRetirement
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentFlatten

/-! Exact final branches of the actual thirteen-instruction preparation listings. The live
source-correct state is measured and retired with its syndrome record and weight retained.
The original source-body bridge and machine admission remain explicit, separate conclusions. -/
namespace FormalRV.Examples.EncoderPhase.FinalExecution

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemPhysicalInstrument SystemInstrumentTransport SystemInstrumentSequence
open SystemReadoutRetirement PhysicalExecution LivePreparation

noncomputable def checkZ := FormalRV.PauliRotation.axisMat 3 [⟨2, .z⟩]
noncomputable def vacant := PreparationExecution.pureDensity (EncoderZeroState.state 3)

theorem check_fixed : checkZ * density = density ∧ density * checkZ = density := by
  simpa only [checkZ, SignedPauliMatrix.signedMatrix, SignedPauliMatrix.phaseScalar, one_smul]
    using density_rows ⟨.plus, [.I, .I, .Z]⟩ (by simp [rows])

theorem retained_branch (μ : ℂ) (b : Bool) :
    branch checkZ b (resetWires [(0 : Fin 3), 1] (μ • density)) =
      resetWires [(0 : Fin 3), 1] (if b then 0 else μ • density) := by
  have commute : branch checkZ b (resetWires [(0 : Fin 3), 1] (μ • density)) =
      resetWires [(0 : Fin 3), 1] (branch checkZ b (μ • density)) :=
    disjoint_readout (2 : Fin 3) .z [0, 1] (by decide +kernel) b (μ • density)
  rw [commute]
  congr 1
  apply fixed_branch
  · rw [Matrix.mul_smul, check_fixed.1]
  · rw [Matrix.smul_mul, check_fixed.2]

theorem retired_branch (μ : ℂ) (b : Bool) :
    resetWires [(2 : Fin 3)]
        (branch checkZ b (resetWires [(0 : Fin 3), 1] (μ • density))) =
      if b then 0 else μ • vacant := by
  rw [retained_branch, PhysicalInitialization.arena_reset]
  cases b
  · simp only [Bool.false_eq_true, if_false, Matrix.trace_smul, normalized.1, smul_eq_mul,
      mul_one]
    rfl
  · simp only [if_true, Matrix.trace_zero, zero_smul]

noncomputable def output (state : DensityState (Fin 8)) : List (DensityState (Fin 8)) :=
  [measuredState state .m 0 false (Matrix.trace state.quantum • vacant),
    measuredState state .m 0 true 0]

theorem suffix_run (a b c d : SysOp)
    (ha : SystemPhysicalInstrument.read Automatic.env block a = some (.retire [0, 1]))
    (hb : SystemPhysicalInstrument.read Automatic.env block b = some (.measure 2 .m 0))
    (hc : SystemPhysicalInstrument.read Automatic.env block c = some (.retire [2]))
    (hd : SystemPhysicalInstrument.read Automatic.env block d = some .service)
    (μ : ℂ) (state : DensityState (Fin 8)) (live : state.quantum = μ • density) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram [a, b, c, d]) state =
      .ok [measuredState state .m 0 false (μ • vacant), measuredState state .m 0 true 0] := by
  simp only [Materialize.asProgram, List.foldr_cons, List.foldr_nil, run, leaf,
    ha, hb, hc, hd, Action.step, channel, SystemInstrumentQuantum.measure, List.map_cons,
    List.map_nil, pureStep, follow, collect, List.append_nil, List.cons_append,
    measuredState, State.write]
  change (Except.ok [measuredState state .m 0 false
      (resetWires [(2 : Fin 3)] (branch checkZ false
        (resetWires [(0 : Fin 3), 1] state.quantum))),
    measuredState state .m 0 true (resetWires [(2 : Fin 3)] (branch checkZ true
      (resetWires [(0 : Fin 3), 1] state.quantum)))] : Result _) = _
  rw [live, retired_branch, retired_branch]
  rfl

theorem suffix_all_profiles (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (μ : ℂ) (state : DensityState (Fin 8)) (live : state.quantum = μ • density) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (ops.drop 9)) state =
      .ok [measuredState state .m 0 false (μ • vacant), measuredState state .m 0 true 0] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals exact suffix_run _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) μ state live

theorem leaves_succeed (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops]) :
    ∀ op ∈ ops, Succeeds (leaf block Automatic.env 0 op) := by
  have known := all_instructions_recognized
  rw [List.all_eq_true] at known
  have each := known ops member
  rw [List.all_eq_true] at each
  intro op present
  have accepted := (Option.some_get (each op present)).symm
  exact SystemPhysicalWord.read_succeeds _ _ _ _ accepted 0

theorem listing_complete (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram ops) state = .ok (output state) := by
  have splitOps : ops = ops.take 9 ++ ops.drop 9 := (List.take_append_drop 9 ops).symm
  conv_lhs => rw [splitOps]
  rw [program_append _ _ _ _ _ _
    (fun op present ↦ leaves_succeed ops member op (List.mem_of_mem_take present)),
    live_all_profiles ops member state]
  simp only [follow, collect]
  rw [suffix_all_profiles ops member (Matrix.trace state.quantum) _ rfl]
  rfl

theorem parsed_listings :
    Lifetimes.flatten Baseline.program.body = some Baseline.ops ∧
    Lifetimes.flatten SlowRoute.program.body = some SlowRoute.ops ∧
    Lifetimes.flatten SlowDecode.program.body = some SlowDecode.ops ∧
    Lifetimes.flatten SlowPrepare.program.body = some SlowPrepare.ops := by
  decide +kernel

theorem parsed_complete (program : SysProg) (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (flat : Lifetimes.flatten program = some ops) (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0 program state =
      .ok (output state) := by
  rw [SystemInstrumentFlatten.run_flatten _ _ _ _ program ops flat (leaves_succeed ops member)]
  exact listing_complete ops member state

theorem execute_complete (program : SysProg) (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (flat : Lifetimes.flatten program = some ops) (state : DensityState (Fin 8)) :
    execute (leaf block) [] [] 0 Automatic.env 0 program state = .ok (output state) := by
  change run (leaf block) (fun name _ _ _ ↦ .error (.callFuel name))
    Automatic.env 0 program state = _
  rw [SystemInstrumentFlatten.calls_irrelevant _ _
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) _ _ program ops flat]
  exact parsed_complete program ops member flat state

theorem all_programs_complete (state : DensityState (Fin 8)) :
    execute (leaf block) [] [] 0 Automatic.env 0 Baseline.program.body state =
        .ok (output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowRoute.program.body state =
        .ok (output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowDecode.program.body state =
        .ok (output state) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 SlowPrepare.program.body state =
        .ok (output state) := by
  exact ⟨execute_complete _ _ (by simp) parsed_listings.1 state,
    execute_complete _ _ (by simp) parsed_listings.2.1 state,
    execute_complete _ _ (by simp) parsed_listings.2.2.1 state,
    execute_complete _ _ (by simp) parsed_listings.2.2.2 state⟩

theorem vacant_normalized : Matrix.trace vacant = 1 :=
  EncoderMaintenance.pure_trace _ (EncoderZeroState.normalized 3)

theorem output_weights (state : DensityState (Fin 8)) :
    ((output state).map weight) = [weight state, 0] := by
  have hv : Matrix.trace (show Matrix (Fin 8) (Fin 8) ℂ from vacant) = 1 := vacant_normalized
  simp only [output, List.map_cons, List.map_nil, weight, measuredState,
    Matrix.trace_smul, hv, smul_eq_mul, mul_one, Matrix.trace_zero]

/-- The live source state and exact final branches accompany the original machine certificate.
Checking only the final vacant arena would erase preparation mistakes, so the live conclusion
is deliberately part of this theorem. -/
theorem source_to_final (state : DensityState (Fin 8)) (input_trace : weight state = 1) :
    ArtifactSurface.significantLines qecText = (ArtifactSurface.targetLines source).dropLast ∧
    PreparationSourceRegion.read source code Baseline.timing Automatic.env Baseline.ops =
        some SourceAutomatic.receipt ∧
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (Baseline.ops.take 9)) state =
      .ok [{quantum := density, records := state.records}] ∧
    MaintenanceQuantum.InCode code 3 0 density ∧
    (∀ p, CodeInterpretation.selectedLogical code .y 0 = some p →
      SignedPauliMatrix.signedMatrix 3 (AddressedPauliMatrix.ambient 3 code.n id p) * density =
        density) ∧
    execute (leaf block) [] [] 0 Automatic.env 0 Baseline.program.body state =
      .ok (output state) ∧
    (output state).map weight = [1, 0] ∧
    WholeTraceSSA.check Baseline.program.env Baseline.ops = true ∧
    TextResourceAudit.ScheduledMatches Baseline.certificate 3 3100 := by
  have live := live_source_correct state input_trace
  exact ⟨source_text, source_link, live.1, live.2.2.2.1, live.2.2.2.2,
    (all_programs_complete state).1, by rw [output_weights, input_trace],
    Baseline.executed_trace_ssa_checked, baseline_exact⟩

#verify_clean check_fixed
#verify_clean retained_branch
#verify_clean retired_branch
#verify_clean suffix_run
#verify_clean suffix_all_profiles
#verify_clean leaves_succeed
#verify_clean listing_complete
#verify_clean parsed_listings
#verify_clean parsed_complete
#verify_clean execute_complete
#verify_clean all_programs_complete
#verify_clean vacant_normalized
#verify_clean output_weights
#verify_clean source_to_final

end FormalRV.Examples.EncoderPhase.FinalExecution
