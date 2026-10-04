import FormalRV.Examples.EncoderPhase.BorrowedCaller
import FormalRV.Compile.System.Physical.SystemFramedInstrument

/-! Complete framed execution of the actual resource-admitted gadget call. The original
dispatcher runs all thirteen operations, retaining both measurement branches, including the
zero-weight outcome. The earlier live source-state theorem remains separately necessary. -/
namespace FormalRV.Examples.EncoderPhase.CompleteCaller

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentQuantum SystemInstrumentTransport SystemInstrumentBlock
open PreparationExecution PhysicalExecution BorrowedCaller
open scoped Kronecker

theorem local_complete (state : DensityState (Fin 8)) :
    execute (SystemPhysicalInstrument.leaf block) program.gadgets program.witness 1 env 0
      program.body state = .ok (FinalExecution.output state) := by
  exact (InterleavedAllocation.complete state).1

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def output (state : DensityState (S × Fin 8)) :
    List (DensityState (S × Fin 8)) :=
  [measuredState state .m 0 false (partialTrace state.quantum ⊗ₖ FinalExecution.vacant),
    measuredState state .m 0 true 0]

theorem output_block (state : DensityState (S × Fin 8)) (a b : S) :
    resultMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (.ok (output state)) =
      .ok (FinalExecution.output (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state)) := by
  simp only [output, FinalExecution.output, resultMap, List.map_cons, List.map_nil,
    stateMap, measuredState, State.write, block_tensor, block_zero, trace_block]

/-- Local whole-gadget correctness determines the complete entangled caller result. -/
theorem execute_complete [Nonempty S] (state : DensityState (S × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) program.gadgets program.witness 1 env 0
      program.body state = .ok (output state) := by
  apply results_joint
  intro a b
  rw [SystemFramedInstrument.execute_block block a b program.gadgets program.witness 1 env 0
    program.body state, local_complete]
  exact (output_block state a b).symm

theorem output_weights (state : DensityState (S × Fin 8)) :
    (output state).map weight = [trace state.quantum, 0] := by
  have vacant : trace (show Matrix (Fin 8) (Fin 8) ℂ from FinalExecution.vacant) = 1 :=
    FinalExecution.vacant_normalized
  simp only [output, List.map_cons, List.map_nil, weight, measuredState, State.write,
    Matrix.trace_kronecker, vacant, mul_one, trace_partialTrace, Matrix.trace_zero]

theorem caller_preserved (state : DensityState (S × Fin 8)) :
    ((output state).map (fun next ↦ partialTrace next.quantum)) =
      [partialTrace state.quantum, 0] := by
  have vacant : trace (show Matrix (Fin 8) (Fin 8) ℂ from FinalExecution.vacant) = 1 :=
    FinalExecution.vacant_normalized
  simp only [output, List.map_cons, List.map_nil, measuredState, State.write,
    PreparedHelperTrace.tensor_trace, vacant, one_smul]
  congr 2
  ext i j
  simp [PreparationExecution.partialTrace]

/-- The concrete two-data-qubit caller has both a full quantum result and machine certificate. -/
theorem complete (state : DensityState (Fin 4 × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) program.gadgets program.witness 1 env 0
      program.body state = .ok (output state) ∧
    TextResourceAudit.ScheduledMatches certificate 5 3300 :=
  ⟨execute_complete state, resources⟩

#verify_clean local_complete
#verify_clean output_block
#verify_clean execute_complete
#verify_clean output_weights
#verify_clean caller_preserved
#verify_clean complete

end FormalRV.Examples.EncoderPhase.CompleteCaller
