import FormalRV.Examples.GuardedInstrument.Quantum
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTrace

namespace FormalRV.Examples.GuardedInstrument.Traces
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTransport
open SystemInstrumentTrace

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def starts (result : Result (Events × List Event)) : Except Error (List (List Nat)) :=
  result.map fun states ↦ states.map fun state ↦ state.quantum.2.map Event.start

theorem actual_guard_traces :
    starts (execute (leaf logLeaf) [] [] 0 env 0 branching.body
      (attach [] initial)) = .ok [
        [0, 100], [0, 100, 300, 400, 700], [0, 100, 300, 400, 600, 700]] := by decide +kernel

theorem actual_call_traces :
    starts (execute (leaf logLeaf) calling.gadgets [("g", 2)] 2 env 0 calling.body
      (attach [] initial)) = .ok [[0, 100], [0, 100, 350, 850]] := by decide +kernel

def accesses (result : Result (Events × List Event)) :=
  result.map fun states ↦ states.map fun state ↦ state.quantum.2.map fun event ↦
    (Lifetimes.keysOf event.environment 1 event.instruction.qubits, event.reads, event.writes)

theorem call_scope_is_retained :
    (accesses (execute (leaf logLeaf) calling.gadgets [("g", 2)] 2 env 0 calling.body
      (attach [] initial))).map (fun branches ↦ branches.map
        (fun events ↦ events.map (fun event ↦ event.1))) =
      .ok [[[(.data, 0)], []], [[(.data, 0)], [], [(.data, 2)], [(.data, 3)]]] := by decide +kernel

theorem reads_and_writes_are_retained :
    (accesses (execute (leaf logLeaf) [] [] 0 env 0 branching.body
      (attach [] initial))).map (fun branches ↦ branches.map
        (fun events ↦ events.map (fun event ↦ event.2))) = .ok [
      [([], [(.c, 0)]), ([(.c, 0)], [])],
      [([], [(.c, 0)]), ([(.c, 0)], []), ([], [(.c, 1)]), ([(.c, 1)], []), ([], [])],
      [([], [(.c, 0)]), ([(.c, 0)], []), ([], [(.c, 1)]), ([(.c, 1)], []),
        ([], []), ([], [])]] := by rfl

theorem missing_call_not_hidden :
    starts (execute (leaf logLeaf) calling.gadgets [("g", 2)] 1 env 0 calling.body
      (attach [] initial)) = .error (.callFuel "pulse") := by decide +kernel

/-- The same instrumentation applied to the actual physical matrix interpreter preserves
every density and classical record, not just the finite control observations above. -/
theorem physical_projection (fuel : Nat) (scope : Environment) (offset : Nat)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (body : SysProg) :
    Transports Prod.fst
      (execute (leaf Quantum.leaf) gadgets globals fuel scope offset body)
      (execute Quantum.leaf gadgets globals fuel scope offset body) :=
  execution_project Quantum.leaf gadgets globals fuel scope offset body

theorem snapshot_trace :
    starts (run (leaf logLeaf) (fun _ _ _ ↦ pureStep) env 0
      (.guard selector (.seq (.op overwrite) pulse))
      (attach [] (initial.write .c 0 true))) = .ok [[0, 100], [0, 100]] := by decide +kernel

#verify_clean actual_guard_traces
#verify_clean actual_call_traces
#verify_clean call_scope_is_retained
#verify_clean reads_and_writes_are_retained
#verify_clean missing_call_not_hidden
#verify_clean physical_projection
#verify_clean snapshot_trace

end FormalRV.Examples.GuardedInstrument.Traces
