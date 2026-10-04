import FormalRV.Examples.GuardedInstrument.Traces
import FormalRV.QParamSpecSys.Instrument.SystemGadgetRegistry

/-! The parsed pulse exports its physical action and exact local trace. Its wrapper uses only
that contract. Contracts quantify over the input matrix, records, call start and caller history. -/
namespace FormalRV.Examples.GuardedInstrument.TraceContracts

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTransport SystemInstrumentConservation
open SystemInstrumentTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Density := Matrix (Fin 16) (Fin 16) ℂ

def pulseInstruction : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.add (.var "q") (.var "g"))],
    startAt := ⟨.lit 0, .ns⟩ }

theorem pulse_source : Quantum.pulseGadget.body = .op pulseInstruction := by rfl

def pulseScope (q : Nat) : Environment :=
  Materialize.envOf [("q", q), ("g", 2), ("g", 2)]

def pulseEvent (q start : Nat) : Event := ⟨pulseScope q, start, pulseInstruction⟩

noncomputable def pulseSummary (q start : Nat)
    (state : State Density) : List (State (Density × List Event)) :=
  let operator := Quantum.wire (q + 2) FormalRV.Framework.hMatrix
  [attach [pulseEvent q start]
    { state with quantum := operator * state.quantum * operator.conjTranspose }]

theorem pulse_local (q start : Nat) (bound : q < 2) :
    FreshSummary (execute (leaf Quantum.leaf) calling.gadgets [("g", 2)] 0
      (pulseScope q) start Quantum.pulseGadget.body) (pulseSummary q start) := by
  intro state
  rw [pulse_source]
  change record (pulseEvent q start)
    (Quantum.leaf (pulseScope q) start pulseInstruction) (attach [] state) = _
  have inRange : q + 2 < 4 := by omega
  have action : Quantum.leaf (pulseScope q) start pulseInstruction =
      SystemInstrumentQuantum.unitary
        (Quantum.wire (q + 2) FormalRV.Framework.hMatrix) := by
    simp [Quantum.leaf, pulseInstruction, Site.dataAt, pulseScope, Materialize.envOf,
      nexpr_eval, inRange]
  rw [action]
  rfl

theorem pulse_exported (q start : Nat) (bound : q < 2) :
    SystemInstrumentSummary.Realizes
      (dispatch (leaf Quantum.leaf) calling.gadgets [("g", 2)] 1 "pulse" [q, 2] start)
      (exportSummary (pulseSummary q start)) :=
  SystemInstrumentTrace.dispatch_realizes Quantum.leaf calling.gadgets [("g", 2)] 0
    "pulse" [q, 2] start Quantum.pulseGadget (pulseSummary q start)
    (by decide +kernel) (by rfl) (pulse_local q start bound)

/-- The wrapper does not reopen the pulse body or its matrix action. -/
theorem wrapper_local (q start : Nat) (bound : q < 2) :
    FreshSummary (execute (leaf Quantum.leaf) calling.gadgets [("g", 2)] 1
      (Materialize.envOf [("q", q), ("g", 2)]) start Quantum.wrapperGadget.body)
      (pulseSummary q (start + 50)) := by
  intro state
  change dispatch (leaf Quantum.leaf) calling.gadgets [("g", 2)] 1
    "pulse" [q, 2] (start + 50) (attach [] state) = _
  rw [pulse_exported q (start + 50) bound]
  rfl

theorem wrapper_exported (q start : Nat) (bound : q < 2) :
    SystemInstrumentSummary.Realizes
      (dispatch (leaf Quantum.leaf) calling.gadgets [("g", 2)] 2 "wrapper" [q] start)
      (exportSummary (pulseSummary q (start + 50))) :=
  SystemInstrumentTrace.dispatch_realizes Quantum.leaf calling.gadgets [("g", 2)] 1
    "wrapper" [q] start Quantum.wrapperGadget (pulseSummary q (start + 50))
    (by decide +kernel) (by rfl) (wrapper_local q start bound)

theorem pulse_start (q start : Nat) : (pulseEvent q start).start = start := by
  simp [Event.start, pulseEvent, pulseInstruction, Time.toNs,
    nexpr_eval]

/-- A caller sees one successful family contract, with checked arity and address range. -/
noncomputable def wrapperEntry :
    SystemGadgetRegistry.Entry (leaf Quantum.leaf) calling.gadgets [("g", 2)] 2 where
  name := "wrapper"
  accepts := fun args _ ↦ match args with
    | [q] => decide (q < 2)
    | _ => false
  summary := fun args start ↦ exportSummary (pulseSummary (args.headD 0) (start + 50))
  sound := by
    intro args start accepted
    cases args with
    | nil => cases accepted
    | cons q rest =>
      cases rest with
      | nil => exact wrapper_exported q start (of_decide_eq_true accepted)
      | cons next rest => cases accepted

theorem caller_contracts_checked :
    SystemGadgetRegistry.check [wrapperEntry] env 0 calling.body = true := by decide +kernel

/-- The real guarded caller and loop now use the opaque trace contract automatically. -/
theorem caller_cached :
    execute (leaf Quantum.leaf) calling.gadgets [("g", 2)] 2 env 0 calling.body =
      run (leaf Quantum.leaf) (SystemGadgetRegistry.calls [wrapperEntry]) env 0 calling.body :=
  SystemGadgetRegistry.execute [wrapperEntry] env 0 calling.body caller_contracts_checked

theorem caller_cached_projects :
    Transports Prod.fst
      (run (leaf Quantum.leaf) (SystemGadgetRegistry.calls [wrapperEntry]) env 0 calling.body)
      (execute Quantum.leaf calling.gadgets [("g", 2)] 2 env 0 calling.body) := by
  rw [← caller_cached]
  exact execution_project Quantum.leaf calling.gadgets [("g", 2)] 2 env 0 calling.body

theorem missing_contract_refused :
    SystemGadgetRegistry.check ([] : List (SystemGadgetRegistry.Entry
      (leaf Quantum.leaf) calling.gadgets [("g", 2)] 2)) env 0 calling.body = false :=
  by decide +kernel

theorem invalid_instance_refused :
    wrapperEntry.accepts [2] 300 = false ∧ wrapperEntry.accepts [] 300 = false ∧
      wrapperEntry.accepts [0, 2] 300 = false := by decide +kernel

#verify_clean pulse_source
#verify_clean pulse_local
#verify_clean pulse_exported
#verify_clean wrapper_local
#verify_clean wrapper_exported
#verify_clean pulse_start
#verify_clean caller_contracts_checked
#verify_clean caller_cached
#verify_clean caller_cached_projects
#verify_clean missing_contract_refused
#verify_clean invalid_instance_refused

end FormalRV.Examples.GuardedInstrument.TraceContracts
