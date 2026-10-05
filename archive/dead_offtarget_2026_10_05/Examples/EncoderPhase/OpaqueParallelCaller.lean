import FormalRV.Examples.EncoderPhase.ParallelPreparationContracts

/-! The caller composes two proved opaque outputs. It never opens either callee's thirteen
instructions. The existing scheduled execution theorem separately relates this compositional
result to the chronological trace and its full resource/ownership certificate. -/
namespace FormalRV.Examples.EncoderPhase.OpaqueParallelCaller

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemInstrumentSummary SystemInstrumentConservation SystemInstrumentOutcomes
open ParallelGadgetOrdering ParallelPreparationContracts

theorem call_complete (lane : Fin 2) (fuel offset : Nat) :
    Realizes (dispatch (SystemNativeInstrument.leaf placement) program.gadgets program.witness
      (fuel + 1) "preparePhase" [2 + 3 * lane.val, lane.val] offset) (nativeOutput lane) := by
  apply dispatch_realizes _ _ _ fuel _ _ offset gadget _ (by decide +kernel) (by rfl)
  exact common_complete lane fuel offset

noncomputable def summaries (_ : String) (args : List Nat) (_ : Nat) :=
  if args = [2, 0] then nativeOutput 0 else nativeOutput 1

noncomputable def output (state : DensityState (Fin (2 ^ space.width))) :=
  (nativeOutput 0 state).flatMap (nativeOutput 1)

theorem contracts (fuel : Nat) :
    SystemInstrumentTransport.Requirements id (SystemNativeInstrument.leaf placement)
      (SystemNativeInstrument.leaf placement)
      (dispatch (SystemNativeInstrument.leaf placement) program.gadgets program.witness (fuel + 1))
      (fun name args start ↦ asStep (summaries name args start)) program.env 0 program.body := by
  rw [concrete_calls.2]
  change SystemInstrumentTransport.Transports id
      (dispatch _ _ _ (fuel + 1) "preparePhase" [2, 0] 0) (asStep (nativeOutput 0)) ∧
    SystemInstrumentTransport.Transports id
      (dispatch _ _ _ (fuel + 1) "preparePhase" [5, 1] 0) (asStep (nativeOutput 1))
  exact ⟨transports (call_complete 0 fuel 0), transports (call_complete 1 fuel 0)⟩

theorem source_complete (fuel : Nat) (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness (fuel + 1)
      program.env 0 program.body state = .ok (output state) := by
  rw [execute_using _ _ _ _ _ _ _ summaries (contracts fuel), concrete_calls.2]
  change collect (asStep (nativeOutput 1)) (nativeOutput 0 state) = _
  exact collect_summary _ _

theorem scheduled_complete
    (calls : Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram ops) state) = unordered (.ok (output state)) ∧
    TextResourceAudit.ScheduledMatches certificate 8 3300 := by
  have complete := StructuredParallelExecution.complete calls state
  rw [source_complete 4095 state] at complete
  exact complete

theorem four_outcomes (state : DensityState (Fin (2 ^ space.width))) :
    (output state).length = 4 := by
  simp only [output, nativeOutput, SystemGadgetSummary.nativeOutput, framedOutput,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_cons, List.length_nil]

theorem output_records (state : DensityState (Fin (2 ^ space.width))) :
    (output state).map (fun next ↦ (next.records .m 0, next.records .m 1)) =
      [(false, false), (false, true), (true, false), (true, true)] := by
  simp [output, nativeOutput, SystemGadgetSummary.nativeOutput, framedOutput,
    SystemInstrumentTransport.stateMap, measuredState, State.write]

theorem output_weights (state : DensityState (Fin (2 ^ space.width))) :
    (output state).map weight = [weight state, 0, 0, 0] := by
  have vacant : trace (show Matrix (Fin 8) (Fin 8) ℂ from FinalExecution.vacant) = 1 :=
    FinalExecution.vacant_normalized
  simp only [output, nativeOutput, SystemGadgetSummary.nativeOutput, framedOutput,
    SystemInstrumentTransport.stateMap, measuredState, State.write, weight,
    PreparationTrace.trace_submatrix_equiv, Matrix.trace_kronecker,
    vacant, PreparationExecution.trace_partialTrace,
    SystemNativeInstrument.coordinates, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.nil_append, List.append_nil, List.cons_append,
    Matrix.submatrix_zero, Pi.zero_apply, Matrix.trace_zero, mul_one, zero_mul]

#verify_clean call_complete
#verify_clean contracts
#verify_clean source_complete
#verify_clean scheduled_complete
#verify_clean four_outcomes
#verify_clean output_records
#verify_clean output_weights

end FormalRV.Examples.EncoderPhase.OpaqueParallelCaller
