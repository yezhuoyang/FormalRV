import FormalRV.QParamSpecSys.Composition.ExecutionComposition

/-!
# Injective physical-resource relocation

This module relocates physical resources injectively. Quantum keys may cross register namespaces, while
classical record kinds stay fixed (`Renaming`, `Renaming.ofIndices`, `Renaming.comp`). Local instruction
images, `OpImage`, still check allocation and release shape, complete operands, payloads, timing and
record effects; `memory_run`, `protocol_run` and `execution` transport the run. This is the common
execution transport behind the register-preserving compatibility API and borrowed-ancilla placement. No
new machine interpreter or admission predicate is introduced.
-/
namespace FormalRV.QParamSpecSys.ResourceTransport
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

structure Renaming where
  qubit : Lifetimes.Key → Lifetimes.Key
  classical : Protocol.RecordKey → Protocol.RecordKey
  qubit_injective : Function.Injective qubit
  classical_injective : Function.Injective classical
  classical_register : ∀ key, (classical key).1 = key.1

/-- Registers remain distinct while each index space receives its own injective map. -/
def Renaming.ofIndices (q : Reg → Nat → Nat) (c : CReg → Nat → Nat)
    (hq : ∀ reg, Function.Injective (q reg)) (hc : ∀ reg, Function.Injective (c reg)) :
    Renaming where
  qubit key := (key.1, q key.1 key.2)
  classical key := (key.1, c key.1 key.2)
  qubit_injective := by
    rintro ⟨r, i⟩ ⟨s, j⟩ equal
    obtain ⟨rfl, index⟩ := Prod.mk.inj equal
    exact congrArg (Prod.mk r) (hq r index)
  classical_injective := by
    rintro ⟨r, i⟩ ⟨s, j⟩ equal
    obtain ⟨rfl, index⟩ := Prod.mk.inj equal
    exact congrArg (Prod.mk r) (hc r index)
  classical_register _ := rfl

def Renaming.comp (outer inner : Renaming) : Renaming where
  qubit := outer.qubit ∘ inner.qubit
  classical := outer.classical ∘ inner.classical
  qubit_injective := outer.qubit_injective.comp inner.qubit_injective
  classical_injective := outer.classical_injective.comp inner.classical_injective
  classical_register key := (outer.classical_register _).trans (inner.classical_register key)

variable (ρ : Renaming)

@[simp] theorem qubit_equal (a b : Lifetimes.Key) : ρ.qubit a = ρ.qubit b ↔ a = b :=
  ρ.qubit_injective.eq_iff
@[simp] theorem classical_equal (a b : Protocol.RecordKey) :
    ρ.classical a = ρ.classical b ↔ a = b := ρ.classical_injective.eq_iff

@[simp] theorem qubit_beq (a b : Lifetimes.Key) : (ρ.qubit a == ρ.qubit b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp
@[simp] theorem classical_beq (a b : Protocol.RecordKey) :
    (ρ.classical a == ρ.classical b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

@[simp] theorem qubit_contains (keys : List Lifetimes.Key) (key : Lifetimes.Key) :
    (keys.map ρ.qubit).contains (ρ.qubit key) = keys.contains key := by
  apply Bool.eq_iff_iff.mpr
  simp

@[simp] theorem classical_contains (keys : List Protocol.RecordKey) (key : Protocol.RecordKey) :
    (keys.map ρ.classical).contains (ρ.classical key) = keys.contains key := by
  apply Bool.eq_iff_iff.mpr
  simp

@[simp] theorem unique (keys : List Lifetimes.Key) :
    Lifetimes.unique (keys.map ρ.qubit) = Lifetimes.unique keys := by
  simp only [Lifetimes.unique, List.nodup_map_iff ρ.qubit_injective]

/-- Local, state-independent evidence for one instruction at two parameter environments. -/
structure OpImage (fromEnv toEnv : String → Nat) (source target : SysOp) : Prop where
  kind : target.kind = source.kind
  payloads : (Materialize.kindExprs source.kind).map (IdxExpr.eval toEnv) =
    (Materialize.kindExprs source.kind).map (IdxExpr.eval fromEnv)
  start : target.startAt.toNs toEnv = source.startAt.toNs fromEnv
  adaptive : target.adaptive = source.adaptive
  qubits : Lifetimes.keysOf toEnv 1 target.qubits =
    (Lifetimes.keysOf fromEnv 1 source.qubits).map ρ.qubit
  allocation : Lifetimes.allocationKeys toEnv target =
    (Lifetimes.allocationKeys fromEnv source).map ρ.qubit
  release : Lifetimes.releasedKeys toEnv target =
    (Lifetimes.releasedKeys fromEnv source).map ρ.qubit
  work : Lifetimes.workspaceKeys toEnv target =
    (Lifetimes.workspaceKeys fromEnv source).map ρ.qubit
  shape : Lifetimes.shapeOK toEnv target = Lifetimes.shapeOK fromEnv source
  sitesValid : Lifetimes.validSites toEnv 1 target.qubits =
    Lifetimes.validSites fromEnv 1 source.qubits
  reads : Protocol.recordKeys toEnv target.reads =
    (Protocol.recordKeys fromEnv source.reads).map ρ.classical
  writes : Protocol.recordKeys toEnv target.writes =
    (Protocol.recordKeys fromEnv source.writes).map ρ.classical
  readsValid : Protocol.bandsValid toEnv target.reads = Protocol.bandsValid fromEnv source.reads
  writesValid : Protocol.bandsValid toEnv target.writes = Protocol.bandsValid fromEnv source.writes

instance (fromEnv toEnv : String → Nat) (source target : SysOp) :
    Decidable (OpImage ρ fromEnv toEnv source target) := by
  apply decidable_of_iff
    (target.kind = source.kind ∧
      (Materialize.kindExprs source.kind).map (IdxExpr.eval toEnv) =
        (Materialize.kindExprs source.kind).map (IdxExpr.eval fromEnv) ∧
      target.startAt.toNs toEnv = source.startAt.toNs fromEnv ∧
      target.adaptive = source.adaptive ∧
      Lifetimes.keysOf toEnv 1 target.qubits =
        (Lifetimes.keysOf fromEnv 1 source.qubits).map ρ.qubit ∧
      Lifetimes.allocationKeys toEnv target =
        (Lifetimes.allocationKeys fromEnv source).map ρ.qubit ∧
      Lifetimes.releasedKeys toEnv target =
        (Lifetimes.releasedKeys fromEnv source).map ρ.qubit ∧
      Lifetimes.workspaceKeys toEnv target =
        (Lifetimes.workspaceKeys fromEnv source).map ρ.qubit ∧
      Lifetimes.shapeOK toEnv target = Lifetimes.shapeOK fromEnv source ∧
      Lifetimes.validSites toEnv 1 target.qubits = Lifetimes.validSites fromEnv 1 source.qubits ∧
      Protocol.recordKeys toEnv target.reads =
        (Protocol.recordKeys fromEnv source.reads).map ρ.classical ∧
      Protocol.recordKeys toEnv target.writes =
        (Protocol.recordKeys fromEnv source.writes).map ρ.classical ∧
      Protocol.bandsValid toEnv target.reads = Protocol.bandsValid fromEnv source.reads ∧
      Protocol.bandsValid toEnv target.writes = Protocol.bandsValid fromEnv source.writes)
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
  · intro h
    exact ⟨h.kind, h.payloads, h.start, h.adaptive, h.qubits, h.allocation, h.release,
      h.work, h.shape, h.sitesValid, h.reads, h.writes, h.readsValid, h.writesValid⟩

variable {ρ} {fromEnv toEnv : String → Nat} {source target : SysOp}

/-- Nested relocation composes local equations without revisiting either execution proof. -/
theorem OpImage.comp {outer : Renaming} {nextEnv : String → Nat} {next : SysOp}
    (first : OpImage ρ fromEnv toEnv source target)
    (second : OpImage outer toEnv nextEnv target next) :
    OpImage (outer.comp ρ) fromEnv nextEnv source next := by
  refine ⟨second.kind.trans first.kind, ?_, second.start.trans first.start,
    second.adaptive.trans first.adaptive, ?_, ?_, ?_, ?_, second.shape.trans first.shape,
    second.sitesValid.trans first.sitesValid, ?_, ?_, second.readsValid.trans first.readsValid,
    second.writesValid.trans first.writesValid⟩
  · have values := second.payloads
    rw [first.kind] at values
    exact values.trans first.payloads
  all_goals simp only [second.qubits, second.allocation, second.release, second.work,
    second.reads, second.writes, first.qubits, first.allocation, first.release, first.work,
    first.reads, first.writes, List.map_map, Renaming.comp]

theorem OpImage.hold (h : OpImage ρ fromEnv toEnv source target) (timing : SysParams) :
    opHoldNsAt timing toEnv target.kind = opHoldNsAt timing fromEnv source.kind := by
  rw [h.kind]
  have values := h.payloads
  cases kind : source.kind <;> simp_all [opHoldNsAt, Materialize.kindExprs]

theorem OpImage.allocated (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.allocationKeys toEnv target =
      (Lifetimes.allocationKeys fromEnv source).map ρ.qubit := h.allocation

theorem OpImage.released (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.releasedKeys toEnv target =
      (Lifetimes.releasedKeys fromEnv source).map ρ.qubit := h.release

theorem OpImage.used (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.usedKeys toEnv target = (Lifetimes.usedKeys fromEnv source).map ρ.qubit := by
  cases kind : source.kind <;> simp [Lifetimes.usedKeys, h.kind, kind, h.qubits]

variable (ρ)

def lease (item : Lifetimes.Lease) : Lifetimes.Lease := {item with key := ρ.qubit item.key}
def memory (state : Lifetimes.Ledger) : Lifetimes.Ledger :=
  {state with live := state.live.map (lease ρ)}
def record (item : Protocol.Record) : Protocol.Record := {item with key := ρ.classical item.key}
def route (item : Protocol.Route) : Protocol.Route := {item with keys := item.keys.map ρ.qubit}
def protocol (state : Protocol.State) : Protocol.State :=
  {state with records := state.records.map (record ρ), routes := state.routes.map (route ρ)}

@[simp] theorem available (state : Lifetimes.Ledger) (time : Nat) (key : Lifetimes.Key) :
    Lifetimes.available (memory ρ state) time (ρ.qubit key) =
      Lifetimes.available state time key := by
  simp [Lifetimes.available, memory, lease, Function.comp_def]
  rfl

theorem memory_valid (timing : SysParams) (state : Lifetimes.Ledger)
    (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.validStep timing toEnv (memory ρ state) target =
      Lifetimes.validStep timing fromEnv state source := by
  simp only [Lifetimes.validStep, h.start, h.allocated, h.work, h.shape, h.used, h.released,
    ← List.map_append, unique, List.all_map, Function.comp_def, available]
  have hold := h.hold timing
  rw [h.kind] at hold
  simp [memory, lease, Function.comp_def, h.kind, hold]
  rfl

theorem memory_advance (timing : SysParams) (state : Lifetimes.Ledger)
    (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.advance timing toEnv (memory ρ state) target =
      memory ρ (Lifetimes.advance timing fromEnv state source) := by
  simp [Lifetimes.advance, h.start, h.hold timing, h.allocated, h.work, h.used, h.released,
    memory, lease, List.filter_map, List.map_map, Function.comp_def, apply_ite]

theorem memory_step (timing : SysParams) (state : Lifetimes.Ledger)
    (h : OpImage ρ fromEnv toEnv source target) :
    Lifetimes.step timing toEnv (memory ρ state) target =
      (Lifetimes.step timing fromEnv state source).map (memory ρ) := by
  simp only [Lifetimes.step, memory_valid ρ timing state h, memory_advance ρ timing state h]
  split <;> rfl

theorem memory_run (timing : SysParams) {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (state : Lifetimes.Ledger) :
    Lifetimes.run timing toEnv targets (memory ρ state) =
      (Lifetimes.run timing fromEnv sources state).map (memory ρ) := by
  induction images generalizing state with
  | nil => rfl
  | cons h _ ih =>
    simp only [Lifetimes.run, memory_step ρ timing state h]
    cases Lifetimes.step timing fromEnv state _ with
    | none => rfl
    | some next => exact ih next

@[simp] theorem raw_ready (state : Protocol.State) (time : Nat) (key : Protocol.RecordKey) :
    Protocol.rawReady (protocol ρ state) time (ρ.classical key) =
      Protocol.rawReady state time key := by
  simp [Protocol.rawReady, protocol, record, Function.comp_def]
  rfl

@[simp] theorem control_ready (state : Protocol.State) (time : Nat) (key : Protocol.RecordKey) :
    Protocol.controlReady (protocol ρ state) time (ρ.classical key) =
      Protocol.controlReady state time key := by
  simp [Protocol.controlReady, protocol, record, Function.comp_def, ρ.classical_register]
  rfl

@[simp] theorem frame_ready (state : Protocol.State) (time : Nat) (key : Protocol.RecordKey) :
    Protocol.frameReady (protocol ρ state) time (ρ.classical key) =
      Protocol.frameReady state time key := by
  simp [Protocol.frameReady, protocol, record, Function.comp_def]
  rfl

@[simp] theorem route_ready (state : Protocol.State) (time : Nat) (keys : List Lifetimes.Key) :
    Protocol.routeReady (protocol ρ state) time (keys.map ρ.qubit) =
      Protocol.routeReady state time keys := by
  simp only [Protocol.routeReady, protocol, List.any_map, route, List.all_map,
    Function.comp_def, qubit_contains]
  rfl

theorem protocol_valid (state : Protocol.State) (h : OpImage ρ fromEnv toEnv source target) :
    Protocol.validStep toEnv (protocol ρ state) target =
      Protocol.validStep fromEnv state source := by
  have values := h.payloads
  cases kind : source.kind <;>
    simp_all only [Protocol.validStep, Protocol.routeOK, Protocol.recordsOK, h.kind, h.start,
      h.qubits, h.sitesValid, h.reads, h.writes, h.readsValid, h.writesValid, h.adaptive,
      Materialize.kindExprs, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.all_map, List.length_map, List.isEmpty_map, Function.comp_def, raw_ready,
      control_ready, frame_ready, route_ready, unique] <;>
    simp_all [protocol, record, Function.comp_def, ρ.classical_register] <;> rfl

theorem protocol_advance (timing : SysParams) (state : Protocol.State)
    (h : OpImage ρ fromEnv toEnv source target) :
    Protocol.advance timing toEnv (protocol ρ state) target =
      protocol ρ (Protocol.advance timing fromEnv state source) := by
  have containsFunction {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (keys : List α) :
      keys.contains = fun key ↦ decide (key ∈ keys) := by
    funext key
    apply Bool.eq_iff_iff.mpr
    simp
  unfold Protocol.advance
  rw [h.start, h.hold timing, h.kind]
  cases kind : source.kind <;>
    simp only [h.reads, h.writes, h.qubits,
      h.allocated, h.work, h.released, protocol, record, route, List.filter_map, List.map_map,
      Function.comp_def, apply_ite, kind] <;>
    simp [record, route, List.map_map, List.filter_map, Function.comp_def, apply_ite,
      containsFunction, List.any_map] <;> try rfl

theorem protocol_step (timing : SysParams) (state : Protocol.State)
    (h : OpImage ρ fromEnv toEnv source target) :
    Protocol.step timing toEnv (protocol ρ state) target =
      (Protocol.step timing fromEnv state source).map (protocol ρ) := by
  simp only [Protocol.step, protocol_valid ρ state h, protocol_advance ρ timing state h]
  split <;> rfl

theorem protocol_run (timing : SysParams) {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (state : Protocol.State) :
    Protocol.run timing toEnv targets (protocol ρ state) =
      (Protocol.run timing fromEnv sources state).map (protocol ρ) := by
  induction images generalizing state with
  | nil => rfl
  | cons h _ ih =>
    simp only [Protocol.run, protocol_step ρ timing state h]
    cases Protocol.step timing fromEnv state _ with
    | none => rfl
    | some next => exact ih next

theorem protocol_complete (state : Protocol.State) :
    Protocol.complete (protocol ρ state) = Protocol.complete state := by
  simp [Protocol.complete, protocol, record, Function.comp_def, ρ.classical_register]

/-- A caller provides local operand/payload equations, not a new proof of execution. -/
def execution {timing : SysParams} {sources targets : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (cert : ExecutionComposition.Certificate timing fromEnv sources before ports bound) :
    ExecutionComposition.Certificate timing toEnv targets (memory ρ before) (protocol ρ ports) bound
    where
  memoryAfter := memory ρ cert.memoryAfter
  protocolAfter := protocol ρ cert.protocolAfter
  lifetime := by rw [memory_run ρ timing images, cert.lifetime]; rfl
  protocol := by rw [protocol_run ρ timing images, cert.protocol]; rfl
  peakBound := cert.peakBound

#verify_clean memory_run
#verify_clean OpImage.comp
#verify_clean protocol_run
#verify_clean protocol_complete
#verify_clean execution
end FormalRV.QParamSpecSys.ResourceTransport
