import FormalRV.QParamSpecSys.Composition.ExecutionComposition

/-! Uniform translation of an arbitrary finite physical/protocol execution. All readiness
times move with the operations; identities, traffic sizes, durations, and peaks are unchanged.
The incoming state is explicit: this does not invent ready resources at a new call site.
-/
namespace FormalRV.QParamSpecSys.ClockTranslation
open FormalRV.System.SysProg
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def operation (env : String → Nat) (delta : Nat) (op : SysOp) : SysOp :=
  {op with startAt := ⟨.lit (op.startAt.toNs env + delta), .ns⟩}

def lease (delta : Nat) (item : Lifetimes.Lease) : Lifetimes.Lease :=
  {item with busyUntil := item.busyUntil + delta}

def memory (delta : Nat) (state : Lifetimes.Ledger) : Lifetimes.Ledger :=
  ⟨state.live.map (lease delta), state.peak, state.lastStart + delta⟩

def record (delta : Nat) (item : Protocol.Record) : Protocol.Record :=
  ⟨item.key, item.readyAt + delta, item.decodedAt.map (· + delta)⟩

def route (delta : Nat) (item : Protocol.Route) : Protocol.Route :=
  ⟨item.keys, item.readyAt + delta⟩

def protocol (delta : Nat) (state : Protocol.State) : Protocol.State :=
  ⟨state.records.map (record delta), state.routes.map (route delta), state.lastStart + delta⟩

@[simp] theorem start (env : String → Nat) (delta : Nat) (op : SysOp) :
    (operation env delta op).startAt.toNs env = op.startAt.toNs env + delta := rfl

@[simp] theorem allocation (env : String → Nat) (delta : Nat) (op : SysOp) :
    Lifetimes.allocationKeys env (operation env delta op) = Lifetimes.allocationKeys env op := rfl
@[simp] theorem workspace (env : String → Nat) (delta : Nat) (op : SysOp) :
    Lifetimes.workspaceKeys env (operation env delta op) = Lifetimes.workspaceKeys env op := rfl
@[simp] theorem used (env : String → Nat) (delta : Nat) (op : SysOp) :
    Lifetimes.usedKeys env (operation env delta op) = Lifetimes.usedKeys env op := rfl
@[simp] theorem released (env : String → Nat) (delta : Nat) (op : SysOp) :
    Lifetimes.releasedKeys env (operation env delta op) = Lifetimes.releasedKeys env op := rfl
@[simp] theorem shape (env : String → Nat) (delta : Nat) (op : SysOp) :
    Lifetimes.shapeOK env (operation env delta op) = Lifetimes.shapeOK env op := rfl

@[simp] theorem available (delta time : Nat) (state : Lifetimes.Ledger) (key : Lifetimes.Key) :
    Lifetimes.available (memory delta state) (time + delta) key =
      Lifetimes.available state time key := by
  simp [Lifetimes.available, memory, lease, Function.comp_def]

theorem memory_valid (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : Lifetimes.Ledger) (op : SysOp) :
    Lifetimes.validStep timing env (memory delta state) (operation env delta op) =
      Lifetimes.validStep timing env state op := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, Lifetimes.validStep, memory, lease, operation, Lifetimes.available,
    Lifetimes.shapeOK, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
    Lifetimes.releasedKeys, Time.toNs, nexpr_eval, Function.comp_def]
  intros
  rfl

theorem memory_advance (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : Lifetimes.Ledger) (op : SysOp) :
    Lifetimes.advance timing env (memory delta state) (operation env delta op) =
      memory delta (Lifetimes.advance timing env state op) := by
  simp [Lifetimes.advance, memory, operation, lease, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.releasedKeys,
    Time.toNs, nexpr_eval, List.filter_map, List.map_map,
    Function.comp_def, apply_ite, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem memory_step (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : Lifetimes.Ledger) (op : SysOp) :
    Lifetimes.step timing env (memory delta state) (operation env delta op) =
      (Lifetimes.step timing env state op).map (memory delta) := by
  simp only [Lifetimes.step, memory_valid, memory_advance]
  split <;> rfl

theorem memory_run (timing : SysParams) (env : String → Nat) (delta : Nat)
    (ops : List SysOp) (state : Lifetimes.Ledger) :
    Lifetimes.run timing env (ops.map (operation env delta)) (memory delta state) =
      (Lifetimes.run timing env ops state).map (memory delta) := by
  induction ops generalizing state with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, Lifetimes.run, memory_step]
    cases h : Lifetimes.step timing env state op with
    | none => rfl
    | some next => exact ih next

@[simp] theorem decoded_ready (delta time : Nat) (value : Option Nat) :
    (value.map (· + delta)).any (fun ready ↦ decide (ready ≤ time + delta)) =
      value.any (fun ready ↦ decide (ready ≤ time)) := by
  cases value <;> simp [Option.any]

@[simp] theorem raw_ready (delta time : Nat) (state : Protocol.State) (key : Protocol.RecordKey) :
    Protocol.rawReady (protocol delta state) (time + delta) key =
      Protocol.rawReady state time key := by
  simp [Protocol.rawReady, protocol, record, Function.comp_def]

@[simp] theorem control_ready (delta time : Nat) (state : Protocol.State)
    (key : Protocol.RecordKey) :
    Protocol.controlReady (protocol delta state) (time + delta) key =
      Protocol.controlReady state time key := by
  simp [Protocol.controlReady, protocol, record, Function.comp_def]

@[simp] theorem frame_ready (delta time : Nat) (state : Protocol.State)
    (key : Protocol.RecordKey) :
    Protocol.frameReady (protocol delta state) (time + delta) key =
      Protocol.frameReady state time key := by
  simp [Protocol.frameReady, protocol, record, Function.comp_def]

@[simp] theorem route_ready (delta time : Nat) (state : Protocol.State)
    (keys : List Lifetimes.Key) :
    Protocol.routeReady (protocol delta state) (time + delta) keys =
      Protocol.routeReady state time keys := by
  simp [Protocol.routeReady, protocol, route, Function.comp_def]

theorem protocol_valid (env : String → Nat) (delta : Nat)
    (state : Protocol.State) (op : SysOp) :
    Protocol.validStep env (protocol delta state) (operation env delta op) =
      Protocol.validStep env state op := by
  apply Bool.eq_iff_iff.mpr
  cases kind : op.kind <;>
    simp [List.all_eq_true, Function.comp_def, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK, operation, kind,
      protocol, record, Protocol.rawReady, Protocol.controlReady, Protocol.frameReady,
      Protocol.routeReady, route, Time.toNs, nexpr_eval]

theorem protocol_advance (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : Protocol.State) (op : SysOp) :
    Protocol.advance timing env (protocol delta state) (operation env delta op) =
      protocol delta (Protocol.advance timing env state op) := by
  cases kind : op.kind <;>
    simp [Protocol.advance, protocol, operation, record, route, kind,
      Lifetimes.releasedKeys, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
      Time.toNs, nexpr_eval, List.filter_map, List.map_map,
      Function.comp_def, apply_ite, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem protocol_step (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : Protocol.State) (op : SysOp) :
    Protocol.step timing env (protocol delta state) (operation env delta op) =
      (Protocol.step timing env state op).map (protocol delta) := by
  simp only [Protocol.step, protocol_valid, protocol_advance]
  split <;> rfl

theorem protocol_run (timing : SysParams) (env : String → Nat) (delta : Nat)
    (ops : List SysOp) (state : Protocol.State) :
    Protocol.run timing env (ops.map (operation env delta)) (protocol delta state) =
      (Protocol.run timing env ops state).map (protocol delta) := by
  induction ops generalizing state with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, Protocol.run, protocol_step]
    cases h : Protocol.step timing env state op with
    | none => rfl
    | some next => exact ih next

/-- Translate a proved composite execution without rerunning either interpreter. -/
def execution {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (delta : Nat) (cert : ExecutionComposition.Certificate timing env ops before ports bound) :
    ExecutionComposition.Certificate timing env (ops.map (operation env delta))
      (memory delta before) (protocol delta ports) bound where
  memoryAfter := memory delta cert.memoryAfter
  protocolAfter := protocol delta cert.protocolAfter
  lifetime := by rw [memory_run, cert.lifetime]; rfl
  protocol := by rw [protocol_run, cert.protocol]; rfl
  peakBound := cert.peakBound

/-- Recover the execution evidence already established by strict physical admission. -/
def ofVerified {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {width : Nat} {body : SysProg}
    (cert : VerifiedResources.Certificate timing env supply factories width body) :
    ExecutionComposition.Certificate timing env cert.ops
      (Lifetimes.initial (VerifiedResources.dataInputs width)) (Protocol.initial []) cert.ledger.peak := by
  let after := (Protocol.check timing env [] body).get cert.protocol
  have checked : Protocol.check timing env [] body = some after :=
    (Option.some_get cert.protocol).symm
  refine ⟨cert.ledger, after, cert.lifetime, ?_, Nat.le_refl _⟩
  cases ran : Protocol.run timing env cert.ops (Protocol.initial []) with
  | none => simp [Protocol.check, cert.exactTrace, ran] at checked
  | some state =>
    have same : state = after := by
      by_cases complete : Protocol.complete state = true
      · simpa [Protocol.check, cert.exactTrace, ran, complete] using checked
      · simp [Protocol.check, cert.exactTrace, ran, complete] at checked
    simpa only [same] using ran

theorem protocol_complete (delta : Nat) (state : Protocol.State) :
    Protocol.complete (protocol delta state) = Protocol.complete state := by
  simp [Protocol.complete, protocol, record, Function.comp_def]

#verify_clean ofVerified
#verify_clean protocol_complete
#verify_clean memory_run
#verify_clean protocol_run
#verify_clean execution
end FormalRV.QParamSpecSys.ClockTranslation
