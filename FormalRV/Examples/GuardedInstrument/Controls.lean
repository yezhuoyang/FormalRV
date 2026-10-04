import FormalRV.QParamSpecSys.Instrument.SystemInstrumentConservation
import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-! Exact control observations of parsed artifacts. The leaf below logs control flow; it is not
a physical quantum interpreter. Physical trace/positivity is proved in SystemInstrumentQuantum.
Guarded machine admission remains fail-closed. -/

namespace FormalRV.Examples.GuardedInstrument

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument

sys_def branching from "FormalRV/Examples/GuardedInstrument/branching.sysprog"
sys_def calling from "FormalRV/Examples/GuardedInstrument/calls.sysprog"

abbrev Events := List (Nat × Nat × Nat)

def env : Environment := fun name ↦ if name = "g" then 99 else 97

def initial : State Events := ⟨[], fun _ _ ↦ false⟩

def logLeaf : Leaf Events := fun scope offset op state ↦
  let time := offset + op.startAt.toNs scope
  match op.kind with
  | .gate1q gate =>
    .ok [{ state with quantum := state.quantum ++
      [(gate, (op.qubits.headD (Site.dataAt (.lit 0))).idx.eval scope, time)] }]
  | .measure _ =>
    match Protocol.recordKeys scope op.writes with
    | [(reg, index)] =>
      .ok ([false, true].map fun bit ↦
        { (state.write (RecordChannelSchedule.register reg) index bit) with
          quantum := state.quantum ++ [(10, index, time)] })
    | _ => .error .unsupportedLeaf
  | .decodeSyndrome _ => .ok [{ state with quantum := state.quantum ++ [(11, 0, time)] }]
  | _ => .error .unsupportedLeaf

def observe (result : Result Events) : Except Error (List (Events × Bool × Bool)) :=
  result.map fun states ↦ states.map fun state ↦
    (state.quantum, state.records .c 0, state.records .c 1)

/-- One skipped branch and two taken branches; no unused-outcome Cartesian duplication. -/
theorem nested_guard_branches :
    observe (execute logLeaf [] [] 0 env 0 branching.body initial) = .ok [
      ([(10, 0, 0), (11, 0, 100)], false, false),
      ([(10, 0, 0), (11, 0, 100), (10, 1, 300), (11, 0, 400), (0, 2, 700)], true, false),
      ([(10, 0, 0), (11, 0, 100), (10, 1, 300), (11, 0, 400), (2, 2, 600),
        (0, 2, 700)], true, true)] := by decide +kernel

/-- Loop lower bounds, periods, nested call starts and callee globals are all evaluated. -/
theorem scoped_nested_calls :
    observe (execute logLeaf calling.gadgets [("g", 2)] 2 env 0 calling.body initial) = .ok [
      ([(10, 0, 0), (11, 0, 100)], false, false),
      ([(10, 0, 0), (11, 0, 100), (0, 2, 350), (0, 3, 850)], true, false)] :=
  by decide +kernel

theorem reached_call_needs_fuel :
    observe (execute logLeaf calling.gadgets [("g", 2)] 1 env 0 calling.body initial) =
      .error (.callFuel "pulse") := by decide +kernel

def selector : List RecordBand := [⟨.lit 0, .lit 0, .c⟩]

def overwrite : SysOp := {
  kind := .measure 1, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩,
  writes := selector }

def pulse : SysProg := .op {
  kind := .gate1q 2, qubits := [Site.dataAt (.lit 1)], startAt := ⟨.lit 100, .ns⟩ }

/-- Deliberate non-SSA negative fixture: an enclosing decision remains its entry snapshot. -/
theorem enclosing_guard_snapshot :
    observe (run logLeaf (fun _ _ _ ↦ pureStep) env 0
      (.guard selector (.seq (.op overwrite) pulse)) (initial.write .c 0 true)) = .ok [
      ([(10, 0, 0), (2, 1, 100)], false, false),
      ([(10, 0, 0), (2, 1, 100)], true, false)] := by decide +kernel

/-- A new nested guard reads the overwritten value on its own entry. -/
theorem nested_guard_reads_current :
    observe (run logLeaf (fun _ _ _ ↦ pureStep) env 0
      (.guard selector (.seq (.op overwrite) (.guard selector pulse)))
      (initial.write .c 0 true)) = .ok [
      ([(10, 0, 0)], false, false),
      ([(10, 0, 0), (2, 1, 100)], true, false)] := by decide +kernel

theorem grouped_xor_not_flat_conjunction :
    selected env [⟨.lit 0, .lit 1, .c⟩] (fun _ _ ↦ true) = false ∧
      selected env [⟨.lit 0, .lit 0, .c⟩, ⟨.lit 1, .lit 1, .c⟩]
        (fun _ _ ↦ true) = true := by decide +kernel

theorem skipped_missing_call_succeeds :
    observe (execute logLeaf [] [] 0 env 0
      (.guard selector (.call "missing" [] ⟨.lit 0, .ns⟩)) initial) = .ok [([], false, false)] :=
  by decide +kernel

#verify_clean nested_guard_branches
#verify_clean scoped_nested_calls
#verify_clean reached_call_needs_fuel
#verify_clean enclosing_guard_snapshot
#verify_clean nested_guard_reads_current
#verify_clean grouped_xor_not_flat_conjunction
#verify_clean skipped_missing_call_succeeds

end FormalRV.Examples.GuardedInstrument
