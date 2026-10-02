import FormalRV.Examples.CompiledTextGuards.ParametricPaths

/-! Local lifetime/protocol contracts for the direct compiler's arbitrary guarded loop.
The actual two decoded records are preserved, including their production/decoder timestamps.
Every chosen frame reserves its data qubit until completion; skipping it preserves the prior
lease readiness. Counted composition reuses this contract without expanding branch choices. -/
namespace FormalRV.Examples.CompiledTextGuards.ParametricState
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentPaths SystemInstrumentTrace GuardedStateAssembly
open Quantum WholeQuantum ParametricPaths
set_option maxHeartbeats 2000000

def measurementNs (slower : Bool) := if slower then 1100 else 500

theorem timing_table (slower : Bool) : timing slower = if slower then
    ⟨170, 330, 1100, 850, 2300, 2500, 19000, 1200⟩ else
    ⟨70, 180, 500, 350, 900, 1200, 7100, 400⟩ := by
  cases slower <;> decide +kernel

def memory (busy tick : Nat) : Lifetimes.Ledger := ⟨[⟨(.data, 0), busy⟩], 1, tick⟩
def records (slower : Bool) : List Protocol.Record :=
  [⟨(.c, 0), measurementNs slower, some (start slower)⟩,
   ⟨(.c, 1), 2 * measurementNs slower, some (start slower)⟩]
def protocol (slower : Bool) (tick : Nat) : Protocol.State := ⟨records slower, [], tick⟩

def Ready (slower : Bool) (time : Nat) : Assertion := fun m p ↦
  ∃ busy mt pt, m = memory busy mt ∧ p = protocol slower pt ∧
    busy ≤ time ∧ mt ≤ time ∧ pt ≤ time ∧ start slower ≤ time

theorem ready_peak (slower : Bool) (time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready slower time m p) : m.peak ≤ 1 := by
  obtain ⟨busy, mt, pt, rfl, _⟩ := ready
  exact Nat.le_refl _

theorem ready_closed (slower : Bool) (time : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (ready : Ready slower time m p) :
    VerifiedResources.closed m = true ∧ Protocol.complete p = true := by
  obtain ⟨busy, mt, pt, rfl, rfl, _⟩ := ready
  exact ⟨rfl, rfl⟩

def leadBusy (slower chosen : Bool) :=
  if chosen then boundary slower 0 else 2 * measurementNs slower
def leadTick (slower chosen : Bool) := start slower + if chosen then stepNs slower else 0

theorem lead_runs (slower chosen : Bool) :
    Lifetimes.run (timing slower) fixedEnv (ResourcePaths.lead slower chosen)
      (Lifetimes.initial (VerifiedResources.dataInputs 1)) =
      some (memory (leadBusy slower chosen) (leadTick slower chosen)) ∧
    Protocol.run (timing slower) fixedEnv (ResourcePaths.lead slower chosen) (Protocol.initial []) =
      some (protocol slower (leadTick slower chosen)) := by
  cases slower <;> cases chosen <;> decide +kernel

theorem lead_contract (slower : Bool) (n : Nat) :
    Contract (timing slower) fixedEnv 1 (leadLanguage slower n)
      (exactState (Lifetimes.initial (VerifiedResources.dataInputs 1)) (Protocol.initial []))
      (Ready slower (boundary slower 0)) := by
  rintro m p ⟨rfl, rfl⟩ trace ⟨chosen, rfl⟩
  refine ⟨{
    ops := ResourcePaths.lead slower chosen
    reifies := lead_reifies slower n chosen
    execution := {
      memoryAfter := memory (leadBusy slower chosen) (leadTick slower chosen)
      protocolAfter := protocol slower (leadTick slower chosen)
      lifetime := (lead_runs slower chosen).1
      protocol := (lead_runs slower chosen).2
      peakBound := Nat.le_refl _ } }, ?_⟩
  refine ⟨_, _, _, rfl, rfl, ?_⟩
  cases slower <;> cases chosen <;> decide +kernel

def tripTick (slower : Bool) (i : Nat) (chosen : Bool) :=
  boundary slower i + if chosen then stepNs slower else 0
def tripBusy (slower : Bool) (i busy : Nat) (chosen : Bool) :=
  if chosen then boundary slower (i + 1) else busy

theorem trip_runs (slower : Bool) (i busy mt pt : Nat) (chosen : Bool)
    (hb : busy ≤ boundary slower i) (hm : mt ≤ boundary slower i)
    (hp : pt ≤ boundary slower i) :
    Lifetimes.run (timing slower) fixedEnv (tripOps slower i chosen) (memory busy mt) =
      some (memory (tripBusy slower i busy chosen) (tripTick slower i chosen)) ∧
    Protocol.run (timing slower) fixedEnv (tripOps slower i chosen) (protocol slower pt) =
      some (protocol slower (tripTick slower i chosen)) := by
  cases slower <;> cases chosen <;>
    simp [tripOps, ResourcePaths.trip, ClockTranslation.operation, frame,
      SystemGuardRead.operation, Lifetimes.run, Lifetimes.step, Lifetimes.validStep,
      Lifetimes.shapeOK, Lifetimes.unique, Lifetimes.validSites, Lifetimes.keysOf,
      Lifetimes.siteKeys, siteKeysAt, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
      Lifetimes.releasedKeys, Lifetimes.usedKeys, Lifetimes.available, Lifetimes.advance,
      Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, Protocol.rawReady,
      Protocol.frameReady, Protocol.advance, RecordBand.lenOf, band, ns, Time.toNs,
      nexpr_eval, opHoldNsAt, opHoldNs, timing_table,
      memory, protocol, records, measurementNs, tripBusy, tripTick,
      boundary, epoch, period, start, stepNs, Nat.add_mul] at hb hm hp ⊢
  all_goals (try split_ifs) <;> simp_all [Nat.add_assoc] <;> omega

theorem trip_contract (slower : Bool) (n i : Nat) :
    Contract (timing slower) fixedEnv 1 (tripLanguage slower n i)
      (Ready slower (boundary slower i)) (Ready slower (boundary slower (i + 1))) := by
  rintro m p ⟨busy, mt, pt, rfl, rfl, hb, hm, hp, hd⟩ trace ⟨chosen, rfl⟩
  refine ⟨{
    ops := tripOps slower i chosen
    reifies := trip_reifies slower n i chosen
    execution := {
      memoryAfter := memory (tripBusy slower i busy chosen) (tripTick slower i chosen)
      protocolAfter := protocol slower (tripTick slower i chosen)
      lifetime := (trip_runs slower i busy mt pt chosen hb hm hp).1
      protocol := (trip_runs slower i busy mt pt chosen hb hm hp).2
      peakBound := Nat.le_refl _ } }, ?_⟩
  refine ⟨_, _, _, rfl, rfl, ?_⟩
  rw [boundary_step]
  cases chosen <;> simp [tripBusy, tripTick, boundary_step, period] <;> omega

theorem loop_contract (slower : Bool) (n : Nat) :
    Contract (timing slower) fixedEnv 1 (trips (tripLanguage slower n) (List.range n))
      (Ready slower (boundary slower 0)) (Ready slower (boundary slower n)) := by
  simpa only [List.range_eq_range', Nat.zero_add] using
    GuardedStateAssembly.range_contract (tripLanguage slower n)
      (fun i ↦ Ready slower (boundary slower i))
      (fun i m p ready ↦ ready_peak slower _ m p ready)
      (trip_contract slower n) 0 n

theorem program_contract (slower : Bool) (n : Nat) :
    Contract (timing slower) fixedEnv 1 (programLanguage slower n)
      (exactState (Lifetimes.initial (VerifiedResources.dataInputs 1)) (Protocol.initial []))
      (Ready slower (boundary slower n)) :=
  sequence_contract (lead_contract slower n) (loop_contract slower n)

#verify_clean timing_table
#verify_clean ready_peak
#verify_clean ready_closed
#verify_clean lead_runs
#verify_clean lead_contract
#verify_clean trip_runs
#verify_clean trip_contract
#verify_clean loop_contract
#verify_clean program_contract
end FormalRV.Examples.CompiledTextGuards.ParametricState
