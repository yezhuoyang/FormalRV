import FormalRV.Examples.GuardedInstrument.GuardRead
import FormalRV.Examples.GuardedInstrument.TraceContracts
import FormalRV.QParamSpecSys.Instrument.SystemScheduleFloor

namespace FormalRV.Examples.GuardedInstrument.DependencyFloor
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

sys_def charged from "FormalRV/Examples/GuardedInstrument/guard_read.sysprog"

def conditional := GuardRead.Taken.ops.get ⟨4, by decide +kernel⟩
def body : SysProg := .op conditional
def floorNs (timing : SysParams) : Nat :=
  GuardRead.selector.startAt.toNs GuardRead.Taken.program.env + timing.frameUpdateNs

theorem source_shape : charged.body =
    .seq (.op (GuardRead.Taken.ops.get ⟨0, by decide +kernel⟩))
      (.seq (.op (GuardRead.Taken.ops.get ⟨1, by decide +kernel⟩))
        (.seq (.op (GuardRead.Taken.ops.get ⟨2, by decide +kernel⟩))
          (.seq (.op GuardRead.selector) (.guard GuardRead.selector.reads body)))) := rfl

theorem accepted : SystemScheduleFloor.check (floorNs GuardRead.Taken.timing)
    GuardRead.Taken.program.env 0 body = true := by decide +kernel

theorem early_body_refused : SystemScheduleFloor.check (floorNs GuardRead.Taken.timing)
    GuardRead.Taken.program.env 0
      (.op { conditional with startAt := ⟨.lit 4000, .ns⟩ }) = false := by decide +kernel

theorem slower_selector_refused : SystemScheduleFloor.check
    (floorNs { GuardRead.Taken.timing with frameUpdateNs := 1500 })
    GuardRead.Taken.program.env 0 body = false := by decide +kernel

/-- The checked fence preserves physical execution, including every input record and error. -/
theorem physical_execution_unchanged :
    execute (SystemScheduleFloor.leaf 4500 (SystemPhysicalInstrument.leaf GuardRead.arena))
      [] [] 0 GuardRead.Taken.program.env 0 body =
    execute (SystemPhysicalInstrument.leaf GuardRead.arena)
      [] [] 0 GuardRead.Taken.program.env 0 body :=
  SystemScheduleFloor.checked 4500 _ [] [] 0 _ 0 body accepted

theorem actual_body_trace_is_after
    (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs, execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
        [] [] 0 GuardRead.Taken.program.env 0 body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, SystemScheduleFloor.After 4500 next := by
  let outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)) :=
    [attach [⟨GuardRead.Taken.program.env, 0, conditional⟩] state]
  have success : execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
      [] [] 0 GuardRead.Taken.program.env 0 body (attach [] state) = .ok outputs := rfl
  exact ⟨outputs, success, SystemScheduleFloor.checked_trace 4500 _ [] [] 0 _ 0 body
    accepted (attach [] state) (by intro event member; cases member) outputs success⟩

theorem opaque_entry_refused : SystemScheduleFloor.check 4500 GuardRead.Taken.program.env 0
    (.call "wrapper" [.lit 0] ⟨.lit 4450, .ns⟩) = false := by decide +kernel

/-- The ordering rule is independent of the number of loop iterations or nested body size. -/
theorem symbolic_body_after (iterations : Nat) (scope : Environment) (nested : SysProg) :
    SystemScheduleFloor.check 4500 scope 4500
      (.forRange "i" (.lit 0) (.lit iterations) ⟨.lit 100, .ns⟩ nested) = true :=
  SystemScheduleFloor.check_after 4500 scope 4500 _ (Nat.le_refl _)

theorem nested_call_after (start : Nat) (after : 4500 ≤ start) :
    SystemInstrumentConservation.dispatch
      (SystemScheduleFloor.leaf 4500 Quantum.leaf) calling.gadgets [("g", 2)]
      2 "wrapper" [0] start =
    SystemInstrumentConservation.dispatch Quantum.leaf calling.gadgets [("g", 2)]
      2 "wrapper" [0] start :=
  SystemScheduleFloor.dispatch_after 4500 Quantum.leaf calling.gadgets [("g", 2)]
    2 "wrapper" [0] start after

theorem arbitrary_caller_history
    (state : State (Matrix (Fin 4) (Fin 4) ℂ × List Event)) :
    ∃ delta : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena)) [] [] 0
        GuardRead.Taken.program.env 0 body state =
        .ok (delta.map (SystemInstrumentTransport.stateMap (prepend state.quantum.2))) ∧
      (∀ next ∈ delta, SystemScheduleFloor.After 4500 next) ∧
      delta.map (SystemInstrumentTransport.stateMap Prod.fst) =
        [SystemInstrumentTransport.stateMap Prod.fst state] :=
  SystemScheduleFloor.checked_delta 4500 _ [] [] 0 _ 0 body accepted state _ rfl

#verify_clean source_shape
#verify_clean accepted
#verify_clean early_body_refused
#verify_clean slower_selector_refused
#verify_clean physical_execution_unchanged
#verify_clean actual_body_trace_is_after
#verify_clean opaque_entry_refused
#verify_clean symbolic_body_after
#verify_clean nested_call_after
#verify_clean arbitrary_caller_history

end FormalRV.Examples.GuardedInstrument.DependencyFloor
