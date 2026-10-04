import FormalRV.Examples.GuardedInstrument.FixedInterfaces
import FormalRV.QParamSpecSys.Guarded.GuardedStateAssembly

/-! A local readiness invariant for arbitrarily many guarded iterations. The caller supplies
one explicitly measured and decoded record; each selector reads it and each selected pulse uses
the same borrowed data qubit. All branches preserve the actual canonical states. -/
namespace FormalRV.Examples.GuardedInstrument.SymbolicStateLoop
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GuardedStateAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def timing := DynamicPaths.FF.timing
def env : String → Nat := Materialize.envOf []
def memory (busy tick : Nat) : Lifetimes.Ledger := ⟨[⟨(.data, 0), busy⟩], 1, tick⟩
def protocol (tick : Nat) : Protocol.State := ⟨[⟨(.c, 0), 500, some 2000⟩], [], tick⟩

def Ready (time : Nat) : Assertion := fun m p ↦
  ∃ busy mt pt, m = memory busy mt ∧ p = protocol pt ∧
    busy ≤ time ∧ mt ≤ time ∧ pt ≤ time ∧ 2000 ≤ time

theorem ready_mono {a b : Nat} (later : a ≤ b) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready a m p) : Ready b m p := by
  obtain ⟨busy, mt, pt, rfl, rfl, hb, hm, hp, h0⟩ := ready
  exact ⟨busy, mt, pt, rfl, rfl, hb.trans later, hm.trans later, hp.trans later, h0.trans later⟩

theorem ready_peak (time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready time m p) : m.peak ≤ 1 := by
  obtain ⟨busy, mt, pt, rfl, _, _⟩ := ready
  exact Nat.le_refl _

theorem ready_closed (time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready time m p) :
    VerifiedResources.closed m = true ∧ Protocol.complete p = true := by
  obtain ⟨busy, mt, pt, rfl, rfl, _⟩ := ready
  exact ⟨rfl, rfl⟩

def raw (gate : Bool) : SysOp :=
  if gate then
    { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ }
  else SystemGuardRead.operation [⟨.lit 0, .lit 0, .c⟩] ⟨.lit 0, .ns⟩

def operation (gate : Bool) (time : Nat) : SysOp :=
  { raw gate with startAt := ⟨.lit time, .ns⟩ }

def duration (gate : Bool) : Nat := if gate then 150 else 250

sys_def source from "FormalRV/Examples/GuardedInstrument/symbolic_state_loop.sysprog"

def body : SysProg := .seq (.op (operation false 2000))
  (.guard (operation false 2000).reads (.op (operation true 2250)))

def loop : SysProg := .forRange "i" (.lit 0) (.var "n") ⟨.lit 700, .ns⟩ body
def noCalls : CallLanguages := fun _ _ _ _ ↦ False

theorem local_runs (gate : Bool) (time busy mt pt : Nat)
    (hb : busy ≤ time) (hm : mt ≤ time) (hp : pt ≤ time) (h0 : 2000 ≤ time) :
    Lifetimes.run timing env [operation gate time] (memory busy mt) =
      some (memory (if gate then time + 150 else busy) time) ∧
    Protocol.run timing env [operation gate time] (protocol pt) = some (protocol time) := by
  have costs : timing.frameUpdateNs = 250 ∧ timing.gate1qNs = 150 := by decide +kernel
  have recordReady : 500 ≤ time := by omega
  cases gate <;>
    simp [operation, raw, memory, protocol, SystemGuardRead.operation, Lifetimes.run,
      Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK, Lifetimes.unique,
      Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.releasedKeys,
      Lifetimes.usedKeys, Lifetimes.available, Lifetimes.advance,
      Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, Protocol.frameReady,
      Protocol.advance, RecordBand.lenOf, Site.dataAt, Time.toNs,
      nexpr_eval, opHoldNsAt, opHoldNs,
      costs.1, costs.2, hb, hm, hp, h0, recordReady]

theorem local_contract (gate : Bool) (offset base : Nat) (bindings : Materialize.Bindings) :
    Contract timing env 1 (fun events ↦
      events = [⟨Materialize.envOf bindings, offset, operation gate base⟩])
      (Ready (offset + base)) (Ready (offset + base + duration gate)) := by
  intro m p before events permitted
  subst events
  obtain ⟨busy, mt, pt, rfl, rfl, hb, hm, hp, h0⟩ := before
  obtain ⟨ranMemory, ranProtocol⟩ := local_runs gate (offset + base) busy mt pt hb hm hp h0
  refine ⟨{
    ops := [operation gate (offset + base)]
    reifies := ?_
    execution := ⟨_, _, ranMemory, ranProtocol, Nat.le_refl _⟩ }, ?_⟩
  · have closed : Materialize.opClosed bindings (operation gate base) = true := by
      cases gate <;> rfl
    have reified := Reifies.cons (offset := offset) closed Reifies.nil
    convert reified using 1
    cases gate <;> rfl
  · refine ⟨_, offset + base, offset + base, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
      cases gate <;> simp only [duration, Bool.false_eq_true, if_false, if_true] <;> omega

theorem body_plan (n i : Nat) :
    Plan timing env 1 noCalls (Materialize.envOf [("i", i), ("n", n)]) (i * 700) body
      (Ready (2000 + i * 700)) (Ready (2000 + (i + 1) * 700)) := by
  let bindings : Materialize.Bindings := [("i", i), ("n", n)]
  have first : Plan timing env 1 noCalls (Materialize.envOf bindings) (i * 700)
      (.op (operation false 2000)) (Ready (2000 + i * 700)) (Ready (2250 + i * 700)) := by
    apply Plan.weaken (Plan.op (local_contract false (i * 700) 2000 bindings))
    · exact fun m p h ↦ ready_mono (by omega) m p h
    · exact fun m p h ↦ ready_mono (by simp [duration]; omega) m p h
  have second : Plan timing env 1 noCalls (Materialize.envOf bindings) (i * 700)
      (.op (operation true 2250)) (Ready (2250 + i * 700))
      (Ready (2000 + (i + 1) * 700)) := by
    apply Plan.weaken (Plan.op (local_contract true (i * 700) 2250 bindings))
    · exact fun m p h ↦ ready_mono (by omega) m p h
    · exact fun m p h ↦ ready_mono (by simp [duration]; omega) m p h
  exact Plan.seq first (Plan.guard second (ready_peak _)
    (fun m p h ↦ ready_mono (by omega) m p h))

/-- One symbolic body proof supplies every iteration; no Boolean assignment list is built. -/
theorem loop_plan (n : Nat) :
    Plan timing env 1 noCalls (Materialize.envOf [("n", n)]) 0 loop
      (Ready 2000) (Ready (2000 + n * 700)) := by
  apply Plan.counted (fun i ↦ Ready (2000 + i * 700))
    (fun i ↦ ready_peak (2000 + i * 700))
  intro i
  simpa only [SystemInstrumentExpansion.env_cons, nexpr_eval,
    Time.toNs, Nat.zero_add, Nat.mul_one] using body_plan n i

theorem loop_contract (n : Nat) :
    Contract timing env 1 (paths noCalls (Materialize.envOf [("n", n)]) 0 loop)
      (Ready 2000) (Ready (2000 + n * 700)) := assemble (loop_plan n)

def measured : SysOp :=
  { kind := .measure 1, qubits := [Site.dataAt (.lit 0)],
    writes := [⟨.lit 0, .lit 0, .c⟩], startAt := ⟨.lit 0, .ns⟩ }
def decoded : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], reads := [⟨.lit 0, .lit 0, .c⟩],
    startAt := ⟨.lit 500, .ns⟩ }

theorem source_shape : source.body = .seq (.op measured) (.seq (.op decoded) loop) := rfl

def preparation : ExecutionComposition.Certificate timing env [measured, decoded]
    (Lifetimes.initial [(.data, 0)]) (Protocol.initial []) 1 where
  memoryAfter := memory 500 500
  protocolAfter := protocol 500
  lifetime := by decide +kernel
  protocol := by decide +kernel
  peakBound := by decide +kernel

theorem prepared_ready : Ready 2000 preparation.memoryAfter preparation.protocolAfter := by
  exact ⟨500, 500, 500, rfl, rfl, by omega, by omega, by omega, by omega⟩

def measurementOutput : Protocol.State := ⟨[⟨(.c, 0), 500, none⟩], [], 0⟩

def measure_local (bindings : Materialize.Bindings) : LocalImplementation timing env
    (Lifetimes.initial [(.data, 0)]) (Protocol.initial []) 1
    [⟨Materialize.envOf bindings, 0, measured⟩] where
  ops := [measured]
  reifies := Reifies.cons (bindings := bindings) (offset := 0) (by rfl) Reifies.nil
  execution := {
    memoryAfter := memory 500 0
    protocolAfter := measurementOutput
    lifetime := by decide +kernel
    protocol := by decide +kernel
    peakBound := by decide +kernel }

def decode_local (bindings : Materialize.Bindings) : LocalImplementation timing env
    (memory 500 0) measurementOutput 1 [⟨Materialize.envOf bindings, 0, decoded⟩] where
  ops := [decoded]
  reifies := Reifies.cons (bindings := bindings) (offset := 0) (by rfl) Reifies.nil
  execution := {
    memoryAfter := memory 500 500
    protocolAfter := protocol 500
    lifetime := by decide +kernel
    protocol := by decide +kernel
    peakBound := by decide +kernel }

/-- The plan follows the parsed complete source, including the real measure/decode prefix. -/
theorem source_plan (n : Nat) :
    Plan timing env 1 noCalls (Materialize.envOf [("n", n)]) 0 source.body
      (exactState (Lifetimes.initial [(.data, 0)]) (Protocol.initial []))
      (Ready (2000 + n * 700)) := by
  rw [source_shape]
  apply Plan.seq (Plan.op (of_implementation (measure_local [("n", n)])))
  apply Plan.seq (Plan.op (of_implementation (decode_local [("n", n)])))
  apply Plan.weaken (loop_plan n)
  · rintro m p ⟨rfl, rfl⟩
    exact prepared_ready
  · exact fun _ _ h ↦ h

theorem source_contract (n : Nat) :
    Contract timing env 1 (paths noCalls (Materialize.envOf [("n", n)]) 0 source.body)
      (exactState (Lifetimes.initial [(.data, 0)]) (Protocol.initial []))
      (Ready (2000 + n * 700)) := assemble (source_plan n)

sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardedInstrument/symbolic_state_loop.sysprog"
sys_contract_fields specFields "spec" from
  "FormalRV/Examples/GuardedInstrument/symbolic_state_loop.sysprog"

theorem authored_machine :
    AuthoredResourceSpec.machineBinds machineFields source timing
      { DynamicPaths.FF.supply with qubits := 1 } = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨1, 4100⟩ := by decide +kernel

def supported : SystemInstrument.Environment → Nat → SysOp → Bool :=
  fun scope _ op ↦ (SystemPhysicalInstrument.read scope GuardRead.arena op).isSome

theorem source_supported (n : Nat) :
    SystemInstrumentAudit.check supported (fun _ _ _ ↦ false)
      (Materialize.envOf [("n", n)]) 0 source.body = true := by
  rw [source_shape]
  change (List.range n).all (fun _ ↦ true) = true
  simp

theorem physical_succeeds (n : Nat) : SystemInstrumentSequence.Succeeds
    (SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena) [] [] 0
      (Materialize.envOf [("n", n)]) 0 source.body) :=
  SystemInstrumentSuccess.execute_checked _ [] [] 0 supported (fun _ _ _ ↦ false)
    (SystemPhysicalSuccess.leaf_succeeds GuardRead.arena)
    (fun _ _ _ impossible ↦ by cases impossible) _ _ _ (source_supported n)

/-- Successful physical execution is proved, rather than assumed. Every actual outcome obtains
its canonical lifetime/protocol certificate from the symbolic plan. The unallocated ambient
spectator coordinate may be entangled and is untouched by the one-data-qubit source. -/
theorem actual_source_returns (n : Nat)
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs : List (FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      SystemInstrument.execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena)) [] [] 0
        (Materialize.envOf [("n", n)]) 0 source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ implementation : LocalImplementation timing env
        (Lifetimes.initial [(.data, 0)]) (Protocol.initial []) 1 next.quantum.2,
        Ready (2000 + n * 700) implementation.execution.memoryAfter
          implementation.execution.protocolAfter := by
  obtain ⟨physical, success⟩ := physical_succeeds n state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf GuardRead.arena)
    [] [] 0 (Materialize.envOf [("n", n)]) 0 source.body (attach [] state) physical success
  refine ⟨outputs, traced, ?_⟩
  intro next member
  have permitted := actual_path (SystemPhysicalInstrument.leaf GuardRead.arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible) _ _ source.body state outputs
    traced next member
  exact source_contract n _ _ ⟨rfl, rfl⟩ _ permitted

/-- Every path of the arbitrary-count source loop composes with the real preparation prefix.
The resulting certificate contains successful canonical runs and exact returned states. -/
theorem prepared_loop (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 loop events) :
    ∃ implementation : LocalImplementation timing env preparation.memoryAfter
        preparation.protocolAfter 1 events,
      Ready (2000 + n * 700) implementation.execution.memoryAfter
        implementation.execution.protocolAfter ∧
      Nonempty (ExecutionComposition.Certificate timing env
        ([measured, decoded] ++ implementation.ops)
        (Lifetimes.initial [(.data, 0)]) (Protocol.initial []) 1) := by
  obtain ⟨implementation, returned⟩ := loop_contract n _ _ prepared_ready events permitted
  exact ⟨implementation, returned,
    ⟨ExecutionComposition.sequential preparation implementation.execution⟩⟩

#verify_clean ready_mono
#verify_clean ready_peak
#verify_clean ready_closed
#verify_clean local_runs
#verify_clean local_contract
#verify_clean body_plan
#verify_clean loop_plan
#verify_clean loop_contract
#verify_clean source_shape
#verify_clean preparation
#verify_clean prepared_ready
#verify_clean measure_local
#verify_clean decode_local
#verify_clean source_plan
#verify_clean source_contract
#verify_clean authored_machine
#verify_clean source_supported
#verify_clean physical_succeeds
#verify_clean actual_source_returns
#verify_clean prepared_loop
end FormalRV.Examples.GuardedInstrument.SymbolicStateLoop
