import FormalRV.Examples.GuardedInstrument.PotentialSSA
import FormalRV.QParamSpecSys.Guarded.GuardedStateAssembly
import FormalRV.QParamSpecSys.Execution.ProtocolFrameExecution

/-! Local state contracts for the actual nested sense/batch program. Every sense call adds one
fresh decoded record; the unbounded preceding record history is framed without being executed.
Every guard outcome retains its actual qubit readiness and exact protocol state. -/
namespace FormalRV.Examples.GuardedInstrument.NestedState
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GuardedStateAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def timing : SysParams := {
  gate1qNs := 125, gate2qNs := 250, measureNs := 500, resetNs := 800,
  routeLatencyNs := 750, decoderLatencyNs := 1000, magicLatencyNs := 6000,
  frameUpdateNs := 250 }
def env : String → Nat := Materialize.envOf []
def memory (busy tick : Nat) : Lifetimes.Ledger := ⟨[⟨(.data, 0), busy⟩], 1, tick⟩
def record (base time : Nat) : Protocol.Record := ⟨(.c, base), time + 500, some (time + 1500)⟩

def measure (base time : Nat) : SysOp := {
  kind := .measure 1, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit time, .ns⟩,
  writes := [⟨.lit base, .lit base, .c⟩] }
def decode (base time : Nat) : SysOp := {
  kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit time, .ns⟩,
  reads := [⟨.lit base, .lit base, .c⟩] }
def selector (base time : Nat) : SysOp :=
  SystemGuardRead.operation [⟨.lit base, .lit base, .c⟩] ⟨.lit time, .ns⟩
def pulse (time : Nat) : SysOp := {
  kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit time, .ns⟩ }
def ops (base time : Nat) (chosen : Bool) : List SysOp :=
  [measure base time, decode base (time + 500), selector base (time + 1500)] ++
    if chosen then [pulse (time + 1750)] else []
def endTick (time : Nat) (chosen : Bool) := time + if chosen then 1750 else 1500
def endBusy (time : Nat) (chosen : Bool) := time + if chosen then 1875 else 500

def raw (chosen : Bool) : List SysOp :=
  [PotentialSSA.measured, PotentialSSA.decoded, PotentialSSA.selectedRead] ++
    if chosen then [PotentialSSA.pulse] else []
def events (n base time : Nat) (chosen : Bool) : List Event :=
  (raw chosen).map (fun op ↦ ⟨PotentialSSA.localScope n base, time, op⟩)

theorem reifies (n base time : Nat) (chosen : Bool) :
    Reifies (events n base time chosen) (ops base time chosen) := by
  have image := reifies_map [("base", base), ("n", n)] time (raw chosen)
    (by cases chosen <;> rfl)
  convert image using 1
  cases chosen <;>
    simp [ops, raw, measure, decode, selector, pulse, PotentialSSA.measured,
      PotentialSSA.decoded, PotentialSSA.selectedRead, PotentialSSA.pulse, PotentialSSA.record,
      SystemGuardRead.operation, Materialize.instantiateOp, Materialize.literalBindings,
      substOp, substIdx, Time.toNs, nexpr_eval, Site.dataAt]

theorem local_runs (base time busy mt pt : Nat) (chosen : Bool)
    (hb : busy ≤ time) (hm : mt ≤ time) (hp : pt ≤ time) :
    Lifetimes.run timing env (ops base time chosen) (memory busy mt) =
      some (memory (endBusy time chosen) (endTick time chosen)) ∧
    Protocol.run timing env (ops base time chosen) ⟨[], [], pt⟩ =
      some ⟨[record base time], [], endTick time chosen⟩ := by
  cases chosen <;>
    simp [ops, measure, decode, selector, pulse, memory, record, endBusy, endTick,
      SystemGuardRead.operation, Lifetimes.run, Lifetimes.step, Lifetimes.validStep,
      Lifetimes.shapeOK, Lifetimes.unique, Lifetimes.validSites, Lifetimes.keysOf,
      Lifetimes.siteKeys, siteKeysAt, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
      Lifetimes.releasedKeys, Lifetimes.usedKeys, Lifetimes.available, Lifetimes.advance,
      Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, Protocol.rawReady,
      Protocol.frameReady, Protocol.advance, RecordBand.lenOf, Site.dataAt, Time.toNs,
      nexpr_eval, opHoldNsAt, opHoldNs, timing, hb, hm, hp]

/-- Earlier records are kept with their full payloads. Only their fresh-name boundary is public. -/
def Ready (next time : Nat) : Assertion := fun m p ↦
  ∃ busy mt pt records, m = memory busy mt ∧ p = ⟨records, [], pt⟩ ∧
    busy ≤ time ∧ mt ≤ time ∧ pt ≤ time ∧
    ∀ r ∈ records, r.key.1 = .c ∧ r.key.2 < next

theorem ready_peak (next time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready next time m p) : m.peak ≤ 1 := by
  obtain ⟨busy, mt, pt, records, rfl, _, _⟩ := ready
  exact Nat.le_refl _

theorem ready_closed (next time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready next time m p) :
    VerifiedResources.closed m = true ∧ Protocol.complete p = true := by
  obtain ⟨busy, mt, pt, records, rfl, rfl, _, _, _, history⟩ := ready
  refine ⟨rfl, ?_⟩
  apply List.all_eq_true.mpr
  intro r member
  simp [(history r member).1]

theorem traffic_local (base time : Nat) (chosen : Bool) :
    (ops base time chosen).all (fun op ↦ (ProtocolFraming.traffic env op).all
      (fun key ↦ decide (key = (.c, base)))) = true := by
  cases chosen <;>
    simp [ops, measure, decode, selector, pulse, SystemGuardRead.operation,
      ProtocolFraming.traffic, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
      nexpr_eval]

theorem local_contract (n base time : Nat) (chosen : Bool) :
    Contract timing env 1 (fun trace ↦ trace = events n base time chosen)
      (Ready base time) (Ready (base + 1) (time + 2000)) := by
  rintro m p ⟨busy, mt, pt, records, rfl, rfl, hb, hm, hp, history⟩ trace rfl
  obtain ⟨ranMemory, ranProtocol⟩ := local_runs base time busy mt pt chosen hb hm hp
  have separate : ∀ op ∈ ops base time chosen,
      ProtocolFraming.Separate env ⟨records, [], 0⟩ op := by
    intro op member
    refine ⟨?_, by simp⟩
    intro r found touched
    have equal : r.key = (.c, base) := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (traffic_local base time chosen) op member)
        r.key touched)
    have old := (history r found).2
    rw [equal] at old
    exact Nat.lt_irrefl _ old
  have framed := ProtocolFraming.run_framed ranProtocol separate
  refine ⟨{
    ops := ops base time chosen
    reifies := reifies n base time chosen
    execution := {
      memoryAfter := memory (endBusy time chosen) (endTick time chosen)
      protocolAfter := ⟨records ++ [record base time], [], endTick time chosen⟩
      lifetime := ranMemory
      protocol := by simpa [ProtocolFraming.framed] using framed
      peakBound := Nat.le_refl _ } }, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases chosen <;> simp [endBusy]
  · cases chosen <;> simp [endTick]
  · cases chosen <;> simp [endTick]
  · intro r member
    rcases List.mem_append.mp member with old | fresh
    · exact ⟨(history r old).1, (history r old).2.trans (Nat.lt_succ_self base)⟩
    · obtain rfl := List.mem_singleton.mp fresh
      exact ⟨rfl, Nat.lt_succ_self base⟩

def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def senseLanguage (n base time : Nat) : Language :=
  paths noCalls (PotentialSSA.localScope n base) time PotentialSSA.senseBody
def batchLanguage (n base time : Nat) : Language :=
  trips (fun j ↦ senseLanguage n (base + j) (time + j * 2000)) (List.range 2)
def programLanguage (n : Nat) : Language :=
  trips (fun i ↦ batchLanguage n (2 * i) (4000 * i)) (List.range n)

theorem sense_paths (n base time : Nat) (trace : List Event)
    (permitted : senseLanguage n base time trace) :
    ∃ chosen, trace = events n base time chosen := by
  rcases permitted with ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, (rfl | rfl), rfl⟩, rfl⟩, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem sense_contract (n base time : Nat) :
    Contract timing env 1 (senseLanguage n base time)
      (Ready base time) (Ready (base + 1) (time + 2000)) := by
  intro m p before trace permitted
  obtain ⟨chosen, rfl⟩ := sense_paths n base time trace permitted
  exact local_contract n base time chosen m p before _ rfl

/-- The two-call batch is proved once as an ordinary local contract, at any caller epoch. -/
theorem batch_contract (n base time : Nat) :
    Contract timing env 1 (batchLanguage n base time)
      (Ready base time) (Ready (base + 2) (time + 4000)) := by
  have step (j : Nat) : Contract timing env 1
      (senseLanguage n (base + j) (time + j * 2000))
      (Ready (base + j) (time + j * 2000))
      (Ready (base + (j + 1)) (time + (j + 1) * 2000)) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
      sense_contract n (base + j) (time + j * 2000)
  simpa only [batchLanguage, List.range_eq_range', Nat.add_zero, Nat.zero_mul] using
    range_contract _ (fun j ↦ Ready (base + j) (time + j * 2000))
      (fun j ↦ ready_peak _ _) step 0 2

/-- The caller composes the batch contract for arbitrary n, not a list of branch assignments. -/
theorem program_contract (n : Nat) : Contract timing env 1 (programLanguage n)
    (Ready 0 0) (Ready (2 * n) (4000 * n)) := by
  have step (i : Nat) : Contract timing env 1 (batchLanguage n (2 * i) (4000 * i))
      (Ready (2 * i) (4000 * i)) (Ready (2 * (i + 1)) (4000 * (i + 1))) := by
    simpa only [Nat.mul_add, Nat.mul_one] using batch_contract n (2 * i) (4000 * i)
  simpa only [programLanguage, List.range_eq_range', Nat.zero_add, Nat.mul_zero] using
    range_contract _ (fun i ↦ Ready (2 * i) (4000 * i)) (fun i ↦ ready_peak _ _) step 0 n

theorem initially_ready : Ready 0 0 (Lifetimes.initial (VerifiedResources.dataInputs 1))
    (Protocol.initial []) := ⟨0, 0, 0, [], rfl, rfl, by omega, by omega, by omega, by simp⟩

#verify_clean reifies
#verify_clean local_runs
#verify_clean ready_peak
#verify_clean ready_closed
#verify_clean traffic_local
#verify_clean local_contract
#verify_clean sense_paths
#verify_clean sense_contract
#verify_clean batch_contract
#verify_clean program_contract
#verify_clean initially_ready
end FormalRV.Examples.GuardedInstrument.NestedState
