import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTransport
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary

/-! Branch-specific primitive traces produced by the existing executor. Logging neither
changes quantum execution nor adds branch outcomes. Events retain the actual instruction,
lexical environment and absolute scope offset. Guard selection still happens exactly once
at entry; guard-evaluation resource costs are not invented by this observation mechanism. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentTrace

open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg
open SystemInstrument SystemInstrumentTransport SystemInstrumentConservation
set_option autoImplicit false

variable {α ε : Type*}

def attach (history : List ε) (state : State α) : State (α × List ε) :=
  ⟨(state.quantum, history), state.records⟩

def record (event : ε) (step : Step α) : Step (α × List ε) := fun state ↦
  match step (stateMap Prod.fst state) with
  | .error reason => .error reason
  | .ok outputs => .ok (outputs.map (attach (state.quantum.2 ++ [event])))

theorem record_project (event : ε) (step : Step α) :
    Transports Prod.fst (record event step) step := by
  intro state
  unfold record
  cases result : step (stateMap Prod.fst state) with
  | error reason => rfl
  | ok outputs =>
    simp only [resultMap, List.map_map, Function.comp_def, stateMap, attach]
    congr 1
    exact List.map_id outputs

theorem record_success (event : ε) (step : Step α) (state : State (α × List ε))
    (outputs : List (State α)) (success : step (stateMap Prod.fst state) = .ok outputs) :
    record event step state = .ok (outputs.map (attach (state.quantum.2 ++ [event]))) := by
  simp only [record, success]

theorem record_error (event : ε) (step : Step α) (state : State (α × List ε))
    (reason : Error) (failure : step (stateMap Prod.fst state) = .error reason) :
    record event step state = .error reason := by simp only [record, failure]

def prepend (prior : List ε) (payload : α × List ε) : α × List ε :=
  (payload.1, prior ++ payload.2)

/-- A cached callee trace can be appended to any caller history without reopening the callee. -/
theorem record_prepend (prior : List ε) (event : ε) (step : Step α) :
    Transports (prepend prior) (record event step) (record event step) := by
  intro state
  unfold record
  have same : stateMap Prod.fst (stateMap (prepend prior) state) =
      stateMap Prod.fst state := rfl
  rw [same]
  cases step (stateMap Prod.fst state) with
  | error reason => rfl
  | ok outputs =>
    simp only [resultMap, List.map_map, Function.comp_def, stateMap, attach, prepend,
      List.append_assoc]
    rfl

structure Event where
  environment : Environment
  offset : Nat
  instruction : SysOp

def Event.start (event : Event) : Nat :=
  event.offset + event.instruction.startAt.toNs event.environment

def Event.reads (event : Event) : List Protocol.RecordKey :=
  Protocol.recordKeys event.environment event.instruction.reads

def Event.writes (event : Event) : List Protocol.RecordKey :=
  Protocol.recordKeys event.environment event.instruction.writes

def leaf (original : Leaf α) : Leaf (α × List Event) := fun env offset op ↦
  record ⟨env, offset, op⟩ (original env offset op)

/-- The theorem covers nested calls, shadowing loops, runtime guards, all outcomes and errors. -/
theorem execution_project (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) :
    Transports Prod.fst (execute (leaf original) gadgets globals fuel env offset program)
      (execute original gadgets globals fuel env offset program) :=
  execute_all Prod.fst (leaf original) original gadgets globals
    (fun _ _ _ ↦ record_project _ _) fuel env offset program

theorem execution_prepend (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (prior : List Event) :
    Transports (prepend prior) (execute (leaf original) gadgets globals fuel env offset program)
      (execute (leaf original) gadgets globals fuel env offset program) :=
  execute_all (prepend prior) (leaf original) (leaf original) gadgets globals
    (fun _ _ _ ↦ record_prepend prior _ _) fuel env offset program

theorem execution_success (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (state : State (α × List Event)) (outputs : List (State α))
    (success : execute original gadgets globals fuel env offset program
      (stateMap Prod.fst state) = .ok outputs) :
    ∃ traced, execute (leaf original) gadgets globals fuel env offset program state = .ok traced ∧
      traced.map (stateMap Prod.fst) = outputs := by
  have projected := execution_project original gadgets globals fuel env offset program state
  rw [success] at projected
  cases actual : execute (leaf original) gadgets globals fuel env offset program state with
  | error reason => rw [actual] at projected; cases projected
  | ok traced =>
    rw [actual] at projected
    exact ⟨traced, rfl, Except.ok.inj projected⟩

theorem skipped (original : Leaf α) (calls : Calls (α × List Event)) (env : Environment)
    (offset : Nat) (bands : List RecordBand) (body : SysProg) (state : State (α × List Event))
    (disabled : selected env bands state.records = false) :
    run (leaf original) calls env offset (.guard bands body) state = .ok [state] :=
  guard_false _ _ _ _ _ _ _ disabled

theorem entry_snapshot (original : Leaf α) (calls : Calls (α × List Event)) (env : Environment)
    (offset : Nat) (bands : List RecordBand) (first second : SysProg)
    (state : State (α × List Event)) :
    run (leaf original) calls env offset (.guard bands (.seq first second)) state =
      if selected env bands state.records then
        follow (run (leaf original) calls env offset first state)
          (run (leaf original) calls env offset second)
      else .ok [state] := rfl

/-- A local call summary records only that call's delta, independent of caller history. -/
def FreshSummary (step : Step (α × List Event))
    (summary : State α → List (State (α × List Event))) : Prop :=
  ∀ state, step (attach [] state) = .ok (summary state)

theorem with_history (step : Step (α × List Event))
    (summary : State α → List (State (α × List Event)))
    (localProof : FreshSummary step summary)
    (stable : ∀ prior, Transports (prepend prior) step step)
    (state : State (α × List Event)) :
    step state = .ok ((summary (stateMap Prod.fst state)).map
      (stateMap (prepend state.quantum.2))) := by
  have mapped := stable state.quantum.2 (attach [] (stateMap Prod.fst state))
  rw [localProof] at mapped
  have restored : stateMap (prepend state.quantum.2) (attach [] (stateMap Prod.fst state)) =
      state := by simp only [stateMap, prepend, attach, List.append_nil]
  rw [restored] at mapped
  exact mapped.symm

/-- One local proof suffices at every call site with any accumulated caller trace. -/
theorem execute_using_summary (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (summary : State α → List (State (α × List Event)))
    (localProof : FreshSummary (execute (leaf original) gadgets globals fuel env offset program)
      summary) (state : State (α × List Event)) :
    execute (leaf original) gadgets globals fuel env offset program state =
      .ok ((summary (stateMap Prod.fst state)).map (stateMap (prepend state.quantum.2))) :=
  with_history _ summary localProof
    (execution_prepend original gadgets globals fuel env offset program) state

/-- Guarded summaries select by the real entry records, retaining the untouched skipped state. -/
theorem guard_summary (original : Leaf α) (calls : Calls (α × List Event)) (env : Environment)
    (offset : Nat) (bands : List RecordBand) (body : SysProg)
    (summary : State α → List (State (α × List Event)))
    (localProof : FreshSummary (run (leaf original) calls env offset body) summary) :
    FreshSummary (run (leaf original) calls env offset (.guard bands body))
      (fun state ↦ if selected env bands state.records then summary state
        else [attach [] state]) := by
  intro state
  change (if selected env bands state.records then _ else _) =
    Except.ok (if selected env bands state.records then summary state else [attach [] state])
  cases selected env bands state.records
  · rfl
  · exact localProof state

/-- Export a delta through the existing opaque summary interface, retaining caller history. -/
def exportSummary (summary : State α → List (State (α × List Event))) :
    SystemInstrumentSummary.Summary (α × List Event) := fun state ↦
  (summary (stateMap Prod.fst state)).map (stateMap (prepend state.quantum.2))

theorem realizes (step : Step (α × List Event))
    (summary : State α → List (State (α × List Event)))
    (localProof : FreshSummary step summary)
    (stable : ∀ prior, Transports (prepend prior) step step) :
    SystemInstrumentSummary.Realizes step (exportSummary summary) :=
  with_history step summary localProof stable

theorem execute_realizes (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (summary : State α → List (State (α × List Event)))
    (localProof : FreshSummary (execute (leaf original) gadgets globals fuel env offset program)
      summary) :
    SystemInstrumentSummary.Realizes
      (execute (leaf original) gadgets globals fuel env offset program) (exportSummary summary) :=
  execute_using_summary original gadgets globals fuel env offset program summary localProof

/-- Lookup, arity and lexical scope are discharged by the existing dispatcher theorem. -/
theorem dispatch_realizes (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (name : String) (args : List Nat)
    (offset : Nat) (gadget : SysGadget) (summary : State α → List (State (α × List Event)))
    (found : gadgets.find? (fun candidate ↦ candidate.name == name) = some gadget)
    (arity : args.length = gadget.formals.length)
    (child : FreshSummary (execute (leaf original) gadgets globals fuel
      (Materialize.envOf (gadget.formals.zip args ++ globals)) offset gadget.body) summary) :
    SystemInstrumentSummary.Realizes (dispatch (leaf original) gadgets globals
      (fuel + 1) name args offset) (exportSummary summary) :=
  SystemInstrumentSummary.dispatch_realizes _ gadgets globals fuel name args offset gadget
    (exportSummary summary) found arity
    (execute_realizes original gadgets globals fuel _ offset gadget.body summary child)

theorem error_not_summary (reason : Error)
    (summary : State α → List (State (α × List Event))) (state : State α) :
    ¬ FreshSummary (fun _ ↦ .error reason) summary := by
  intro claimed
  cases claimed state

#verify_clean record_project
#verify_clean record_success
#verify_clean record_error
#verify_clean record_prepend
#verify_clean execution_project
#verify_clean execution_prepend
#verify_clean execution_success
#verify_clean skipped
#verify_clean entry_snapshot
#verify_clean with_history
#verify_clean execute_using_summary
#verify_clean guard_summary
#verify_clean realizes
#verify_clean execute_realizes
#verify_clean dispatch_realizes
#verify_clean error_not_summary

end FormalRV.QParamSpecSys.SystemInstrumentTrace
