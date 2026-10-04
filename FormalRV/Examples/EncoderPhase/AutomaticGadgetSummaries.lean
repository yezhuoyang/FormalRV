import FormalRV.Examples.EncoderPhase.OpaqueParallelCaller
import FormalRV.QParamSpecSys.Instrument.SystemGadgetRegistry

/-! Automatic opaque contract lookup for the real two-call source. Unknown instances are
refused. The optional guarded control below tests quantum summary transport only; it does
not claim that guarded resource scheduling has been admitted. -/
namespace FormalRV.Examples.EncoderPhase.AutomaticGadgetSummaries

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrument SystemInstrumentSummary SystemInstrumentQuantum
open ParallelGadgetOrdering ParallelPreparationContracts

noncomputable def entry (lane : Fin 2) (fuel : Nat) :
    SystemGadgetRegistry.Entry (SystemNativeInstrument.leaf placement) program.gadgets
      program.witness (fuel + 1) where
  name := "preparePhase"
  accepts := fun args _ ↦ decide (args = [2 + 3 * lane.val, lane.val])
  summary := fun _ _ ↦ nativeOutput lane
  sound := by
    intro args offset accepted
    have equal : args = [2 + 3 * lane.val, lane.val] := of_decide_eq_true accepted
    subst args
    exact OpaqueParallelCaller.call_complete lane fuel offset

noncomputable def entries (fuel : Nat) := [entry 0 fuel, entry 1 fuel]

theorem checked (fuel : Nat) :
    SystemGadgetRegistry.check (entries fuel) program.env 0 program.body = true := by rfl

theorem source_complete (fuel : Nat) (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness (fuel + 1)
      program.env 0 program.body state = .ok (OpaqueParallelCaller.output state) := by
  rw [SystemGadgetRegistry.execute (entries fuel) program.env 0 program.body (checked fuel),
    concrete_calls.2]
  change FormalRV.QParamPPM.Instrument.collect
    (asStep (nativeOutput 1)) (nativeOutput 0 state) = _
  exact collect_summary _ _

theorem unknown_instances (fuel : Nat) :
    (SystemGadgetRegistry.lookup (entries fuel) "missing" [2, 0] 0).isSome = false ∧
    (SystemGadgetRegistry.lookup (entries fuel) "preparePhase" [2, 1] 0).isSome = false ∧
    (SystemGadgetRegistry.lookup (entries fuel) "preparePhase" [2] 0).isSome = false := by
  exact ⟨rfl, rfl, rfl⟩

theorem no_fuel (state : DensityState (Fin (2 ^ space.width))) :
    ¬ Realizes (SystemInstrumentConservation.dispatch (SystemNativeInstrument.leaf placement)
      program.gadgets program.witness 0 "preparePhase" [2, 0] 0) (nativeOutput 0) :=
  error_not_realizes (.callFuel "preparePhase") (nativeOutput 0) state

def guardBands : List RecordBand := [⟨.lit 7, .lit 7, .c⟩]

theorem guard_checked (fuel : Nat) :
    SystemGadgetRegistry.check (entries fuel) program.env 0
      (.guard guardBands program.body) = true := checked fuel

theorem guarded_complete (fuel : Nat) (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness (fuel + 1)
      program.env 0 (.guard guardBands program.body) state =
      if selected program.env guardBands state.records then
        .ok (OpaqueParallelCaller.output state) else .ok [state] := by
  rw [SystemGadgetRegistry.execute (entries fuel) program.env 0 _ (guard_checked fuel)]
  change (if selected program.env guardBands state.records then
    run _ _ _ _ program.body state else .ok [state]) = _
  rw [← SystemGadgetRegistry.execute (entries fuel) program.env 0 program.body (checked fuel),
    source_complete]

theorem complete
    (calls : Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    SystemInstrumentOutcomes.unordered
        (run (SystemNativeInstrument.leaf placement) calls program.env 0
          (Materialize.asProgram ops) state) =
      SystemInstrumentOutcomes.unordered (.ok (OpaqueParallelCaller.output state)) ∧
    TextResourceAudit.ScheduledMatches certificate 8 3300 ∧
    (OpaqueParallelCaller.output state).map weight = [weight state, 0, 0, 0] := by
  have completed := StructuredParallelExecution.complete calls state
  rw [source_complete 4095 state] at completed
  exact ⟨completed.1, completed.2, OpaqueParallelCaller.output_weights state⟩

#verify_clean checked
#verify_clean source_complete
#verify_clean unknown_instances
#verify_clean no_fuel
#verify_clean guard_checked
#verify_clean guarded_complete
#verify_clean complete

end FormalRV.Examples.EncoderPhase.AutomaticGadgetSummaries
