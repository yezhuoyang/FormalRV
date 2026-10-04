import FormalRV.Examples.CompiledTextGuards.Source
import FormalRV.QParamSpecSys.Certificate.HeaderTiming

/-! Universal control refinement for the complete guarded frame suffix of the actual direct
compiler output, on both authored machines. The two preceding logical measurements and decoder
are included in the text association and VM audit, but their quantum refinement is not claimed
here. This theorem holds for every input density/record state and every natural loop count.
-/
namespace FormalRV.Examples.CompiledTextGuards.Quantum
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument

def inputFile (slowMachine : Bool) := if slowMachine then slow else fast
def timing (slowMachine : Bool) :=
  (HeaderTiming.read (inputFile slowMachine).header).get (by cases slowMachine <;> decide +kernel)
def start (slowMachine : Bool) : Nat := if slowMachine then 4700 else 2200
def stepNs (slowMachine : Bool) : Nat := if slowMachine then 1200 else 400
theorem frame_latency (slowMachine : Bool) :
    (timing slowMachine).frameUpdateNs = stepNs slowMachine := by
  cases slowMachine <;> decide +kernel
def ns (n : Nat) : Time := ⟨.lit n, .ns⟩
def band (lo hi : Nat) : RecordBand := ⟨.lit lo, .lit hi, .c⟩
def frame (z : Bool) (atNs : Nat) (reads : List RecordBand := []) : SysOp :=
  {kind := .pauliFrameUpdate, qubits := [⟨.data, .lit 0, none, some (if z then 2 else 0)⟩],
    startAt := ns atNs, reads := reads}
def reads1 := [band 0 1, band 1 1]
def before (slowMachine : Bool) : List SysProg :=
  [.op (SystemGuardRead.operation [band 0 1] (ns (start slowMachine))),
   .op (SystemGuardRead.operation [band 1 1] (ns (start slowMachine)))]
def body1 (slowMachine : Bool) : SysProg :=
  .op (frame false (start slowMachine + stepNs slowMachine))
def body2 (slowMachine : Bool) : SysProg :=
  .op (frame true (start slowMachine + 3 * stepNs slowMachine) [band 1 1])
def loopBody (slowMachine : Bool) : SysProg :=
  .seq (.op (SystemGuardRead.operation [band 0 0]
    (ns (start slowMachine + 2 * stepNs slowMachine)))) (.guard [band 0 0] (body2 slowMachine))
def target (slowMachine : Bool) : SysProg := QecSystemControl.prepend (before slowMachine)
  (.seq (.guard reads1 (body1 slowMachine))
    (.forRange "i" (.lit 0) (.var "n") (ns (2 * stepNs slowMachine)) (loopBody slowMachine)))

theorem actual_output (slowMachine : Bool) :
    suffix (inputFile slowMachine).body = target slowMachine := by
  cases slowMachine <;> decide +kernel

def receipt (z : Bool) (scope : Environment) (atNs : Nat) :
    DirectFrame.Receipt code scope (.stmt (.frame [factor (if z then .z else .x)]))
      [frame z atNs] where
  factor := factor (if z then .z else .x)
  operation := frame z atNs
  expected := ⟨.plus, [if z then .Z else .X]⟩
  actual := ⟨.plus, [if z then .Z else .X]⟩
  sourceShape := rfl
  systemShape := rfl
  declared := by decide +kernel
  dataFamily := rfl
  closedDepth := rfl
  selected := by cases z <;> rfl
  physical := by cases z <;> rfl
  metadata := rfl
  sameAxes := rfl

def plan1 (slowMachine : Bool) (scope : Environment) (offset : Nat) :
    SystemGuardAssembly.Plan (timing slowMachine) scope offset none [sel 0 2, sel 1 2]
      (QecSystemControl.prepend (before slowMachine) (.guard reads1 (body1 slowMachine))) where
  view := ⟨[
    ⟨scope, offset, SystemGuardRead.operation [band 0 1] (ns (start slowMachine))⟩,
    ⟨scope, offset, SystemGuardRead.operation [band 1 1] (ns (start slowMachine))⟩],
    reads1, body1 slowMachine⟩
  assembled := by
    simp [QecSystemControl.prepend, before, SystemGuardAssembly.read,
      SystemGuardAssembly.prefixCheck, SystemGuardValidation.serviceCheck,
      SystemGuardAssembly.history, SystemPotentialSSA.inventory,
      SystemGuardRead.operation, Protocol.bandsValid, Protocol.recordKeys,
      Protocol.bandKeys, RecordBand.lenOf, band, nexpr_eval]
    decide +kernel
  accepted := by
    cases slowMachine <;>
      simp [SystemGuardAssembly.check, SystemGuardAssembly.traffic, SystemGuardAssembly.finish,
        SystemInstrumentTrace.Event.reads, SystemInstrumentTrace.Event.start,
        SystemSelectors.check, SystemSelectors.expectedGroups, SystemSelectors.sourceKeys,
        SystemSelectors.rangeKeys, SystemSelectors.register, sel, band, reads1,
        Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
        MachineContract.timed, frame_latency, start, stepNs,
        SystemScheduleFloor.check, SystemInstrumentAudit.check, body1, frame, ns,
        SystemGuardRead.operation, Time.toNs, opHoldNsAt, opHoldNs,
        nexpr_eval]

def plan2 (slowMachine : Bool) (scope : Environment) (offset : Nat) :
    SystemGuardAssembly.Plan (timing slowMachine) scope offset none [sel 0 1]
      (loopBody slowMachine) where
  view := ⟨[⟨scope, offset, SystemGuardRead.operation [band 0 0]
    (ns (start slowMachine + 2 * stepNs slowMachine))⟩], [band 0 0], body2 slowMachine⟩
  assembled := by
    simp [loopBody, SystemGuardAssembly.read,
      SystemGuardAssembly.prefixCheck, SystemGuardValidation.serviceCheck,
      SystemGuardAssembly.history, SystemPotentialSSA.inventory,
      SystemGuardRead.operation, Protocol.bandsValid, Protocol.recordKeys,
      Protocol.bandKeys, RecordBand.lenOf, band, nexpr_eval]
  accepted := by
    cases slowMachine <;>
      simp [SystemGuardAssembly.check, SystemGuardAssembly.traffic, SystemGuardAssembly.finish,
        SystemInstrumentTrace.Event.reads, SystemInstrumentTrace.Event.start,
        SystemSelectors.check, SystemSelectors.expectedGroups, SystemSelectors.sourceKeys,
        SystemSelectors.rangeKeys, SystemSelectors.register, sel, band,
        Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
        MachineContract.timed, frame_latency, start, stepNs,
        SystemScheduleFloor.check, SystemInstrumentAudit.check, body2, frame, ns,
        SystemGuardRead.operation, Time.toNs, opHoldNsAt, opHoldNs,
        nexpr_eval]

theorem refinement (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n))
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (calls : Calls (AddressedPauliMatrix.Density code.n)) :
    QecSystemControl.Refines (QecFrameControl.leaf code) sourceCalls
      (SystemFrameExecution.leaf code.n 0 fallback) calls none (timing slowMachine)
      scope offset sourceSuffix (target slowMachine) := by
  apply QecSystemControl.Refines.guardThen (before slowMachine) reads1
    (plan := plan1 slowMachine scope offset)
  · intro part member
    simp only [before, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [SystemGuardAssembly.prefixCheck, SystemGuardValidation.serviceCheck,
        SystemGuardRead.operation, Protocol.bandsValid, Protocol.recordKeys,
        Protocol.bandKeys, RecordBand.lenOf, band, nexpr_eval]
    decide +kernel
  · exact ⟨rfl, rfl⟩
  · exact QecFrameControl.unconditional
      (receipt false scope (start slowMachine + stepNs slowMachine))
      fallback sourceCalls calls offset (timing slowMachine) (body1 slowMachine) rfl
  · apply QecSystemControl.Refines.loop
    intro j member
    apply QecSystemControl.Refines.guard (plan2 slowMachine _ _)
    exact QecFrameControl.conditional
      (receipt true _ (start slowMachine + 3 * stepNs slowMachine))
      [sel 1 2] [band 1 1] rfl rfl fallback sourceCalls calls _ (timing slowMachine)

/-- Source/target equality for every environment and input quantum/record state; actual
SysProg call dispatch is retained, and the proof does not expand the source loop. -/
theorem execution (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n))
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) gadgets globals fuel scope offset
      (suffix (inputFile slowMachine).body) state =
      QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none scope sourceSuffix state := by
  rw [actual_output, SystemInstrumentConservation.execute_eq_run_dispatch]
  exact (congrFun ((refinement slowMachine scope offset fallback sourceCalls _).sound
    (SystemFrameGuard.service_identity code.n 0 fallback)) state).symm

theorem wrong_frame_rejected (scope : Environment) (atNs : Nat) :
    (DirectFrame.certify code scope (.stmt (.frame [factor .z])) [frame false atNs]).isNone =
      true := by rfl

theorem merged_predicate_rejected (slowMachine : Bool) (scope : Environment) (offset : Nat) :
    SystemGuardAssembly.check (timing slowMachine) scope offset none [sel 0 2, sel 1 2]
      {(plan1 slowMachine scope offset).view with bands := [band 0 1]} = false := by rfl

theorem omitted_service_rejected (slowMachine : Bool) (scope : Environment) (offset : Nat) :
    (SystemGuardAssembly.assemble (timing slowMachine) scope offset none [sel 0 2, sel 1 2]
      (.guard reads1 (body1 slowMachine))).isNone = true := by rfl

noncomputable def afterFirst (state : State (AddressedPauliMatrix.Density code.n)) :=
  if SystemSelectors.observed state.records [[(.c, 0), (.c, 1)], [(.c, 1)]] then
    {state with quantum := DirectFrame.action code.n ⟨.plus, [.X]⟩ state.quantum}
  else state

noncomputable def afterTrip (state : State (AddressedPauliMatrix.Density code.n)) :=
  if SystemSelectors.observed state.records [[(.c, 0)]] then
    if SystemSelectors.observed state.records [[(.c, 1)]] then
      {state with quantum := DirectFrame.action code.n ⟨.plus, [.Z]⟩ state.quantum}
    else state
  else state

def iterateState (effect : State α → State α) : Nat → State α → State α
  | 0, state => state
  | n + 1, state => iterateState effect n (effect state)

theorem indices_effect (effect : State α → State α) (indices : List Nat) (state : State α) :
    runIndices (fun _ s ↦ .ok [effect s]) indices state =
      .ok [iterateState effect indices.length state] := by
  induction indices generalizing state with
  | nil => rfl
  | cons head rest ih => simp [runIndices, follow, collect, ih, iterateState]

theorem source_summary (scope : Environment)
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (state : State (AddressedPauliMatrix.Density code.n)) :
    QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none scope sourceSuffix state =
      .ok [iterateState afterTrip (scope "n") (afterFirst state)] := by
  have first (s : State (AddressedPauliMatrix.Density code.n)) :
      QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none scope
        (.guard [sel 0 2, sel 1 2] (.stmt (.frame [factor .x]))) s = .ok [afterFirst s] := by
    change (if SystemSelectors.observed s.records [[(.c, 0), (.c, 1)], [(.c, 1)]] then
      .ok [{s with quantum := DirectFrame.action code.n ⟨.plus, [.X]⟩ s.quantum}]
      else .ok [s]) = (.ok [afterFirst s] : Result (AddressedPauliMatrix.Density code.n))
    split <;> simp_all [afterFirst]
  have trip (inside : Environment) :
      QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none inside
        (.guard [sel 0 1] (.stmt (.condFrame [sel 1 2] [factor .z]))) =
      fun s ↦ .ok [afterTrip s] := by
    funext s
    change (if SystemSelectors.observed s.records [[(.c, 0)]] then
      (if SystemSelectors.observed s.records [[(.c, 1)]] then
        .ok [{s with quantum := DirectFrame.action code.n ⟨.plus, [.Z]⟩ s.quantum}]
        else .ok [s]) else .ok [s]) =
      (.ok [afterTrip s] : Result (AddressedPauliMatrix.Density code.n))
    split
    · split <;> simp_all [afterTrip]
    · simp_all [afterTrip]
  change follow _ _ = _
  rw [first]
  change follow (.ok [afterFirst state])
    (runIndices (fun j ↦ QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none
      (SystemInstrument.bind scope "i" j)
      (.guard [sel 0 1] (.stmt (.condFrame [sel 1 2] [factor .z]))))
      (List.range (scope "n"))) = _
  simp only [trip, follow, collect, indices_effect, List.length_range, List.append_nil]

/-- A successful, nonempty exact output is constructed for every loop count. -/
theorem successful_execution (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n))
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) gadgets globals fuel scope offset
      (suffix (inputFile slowMachine).body) state =
      .ok [iterateState afterTrip (scope "n") (afterFirst state)] := by
  rw [execution slowMachine scope offset fallback sourceCalls gadgets globals fuel state,
    source_summary]

#verify_clean actual_output
#verify_clean frame_latency
#verify_clean receipt
#verify_clean plan1
#verify_clean plan2
#verify_clean refinement
#verify_clean execution
#verify_clean wrong_frame_rejected
#verify_clean merged_predicate_rejected
#verify_clean omitted_service_rejected
#verify_clean indices_effect
#verify_clean source_summary
#verify_clean successful_execution
end FormalRV.Examples.CompiledTextGuards.Quantum
