import FormalRV.Examples.GuardedInstrument.MixedSuffixWork
import FormalRV.QParamSpecSys.Guarded.GuardedStateBoundedRange

/-! Public decoded-record returns let caller frame updates use a gadget without reopening it.
The callee proof establishes those returns once; caller composition uses only that contract. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixState
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GuardedStateAssembly
open NestedState MixedSuffixAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def Decoded (next time : Nat) (protocol : Protocol.State) : Prop :=
  ∀ key, key < next → ∃ record ∈ protocol.records, record.key = (.c, key) ∧
    record.readyAt ≤ time ∧ ∃ finish, record.decodedAt = some finish ∧ finish ≤ time

def Ready (next time : Nat) : Assertion := fun memory protocol ↦
  NestedState.Ready next time memory protocol ∧ Decoded next time protocol

theorem frame_ready {next time : Nat} {protocol : Protocol.State}
    (decoded : Decoded next time protocol) (key : Nat) (present : key < next)
    (later : Nat) (after : time ≤ later) : Protocol.frameReady protocol later (.c, key) = true := by
  obtain ⟨record, member, same, ready, finish, completed, earlier⟩ := decoded key present
  apply List.any_eq_true.mpr
  exact ⟨record, member, by simp [same, completed, ready.trans after, earlier.trans after]⟩

theorem sense_contract (n base time : Nat) : Contract timing env 1
    (senseLanguage n base time) (Ready base time) (Ready (base + 1) (time + 2000)) := by
  intro m p before trace permitted
  obtain ⟨chosen, rfl⟩ := sense_paths n base time trace permitted
  obtain ⟨implementation, returned⟩ := local_contract n base time chosen m p before.1 _ rfl
  rcases before with ⟨⟨busy, mt, pt, records, rfl, rfl, hb, hm, hp, history⟩, decoded⟩
  have separate : ∀ op ∈ ops base time chosen,
      ProtocolFraming.Separate env ⟨records, [], 0⟩ op := by
    intro op member
    refine ⟨?_, by simp⟩
    intro record found touched
    have equal : record.key = (.c, base) := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (traffic_local base time chosen) op member)
        record.key touched)
    have old := (history record found).2
    rw [equal] at old
    exact Nat.lt_irrefl _ old
  have framed := ProtocolFraming.run_framed
    (local_runs base time busy mt pt chosen hb hm hp).2 separate
  have expected : Protocol.run timing env (ops base time chosen) ⟨records, [], pt⟩ =
      some ⟨records ++ [record base time], [], endTick time chosen⟩ := by
    simpa only [ProtocolFraming.framed, List.nil_append, List.append_nil] using framed
  have sameOps := SystemPathReification.unique implementation.reifies
    (NestedState.reifies n base time chosen)
  rw [← sameOps] at expected
  have finalState := Option.some.inj (implementation.execution.protocol.symm.trans expected)
  refine ⟨implementation, returned, ?_⟩
  rw [finalState]
  intro key below
  by_cases old : key < base
  · obtain ⟨r, member, same, ready, finish, completed, earlier⟩ := decoded key old
    exact ⟨r, List.mem_append_left _ member, same, by omega, finish, completed, by omega⟩
  · have equal : key = base := by omega
    subst key
    exact ⟨record base time, List.mem_append_right _ (by simp), rfl,
      by change time + 500 ≤ time + 2000; omega, time + 1500, rfl, by omega⟩

theorem batch_contract (n base time : Nat) : Contract timing env 1
    (batchLanguage n base time) (Ready base time) (Ready (base + 2) (time + 4000)) := by
  have step (j : Nat) : Contract timing env 1
      (senseLanguage n (base + j) (time + j * 2000))
      (Ready (base + j) (time + j * 2000))
      (Ready (base + (j + 1)) (time + (j + 1) * 2000)) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
      sense_contract n (base + j) (time + j * 2000)
  simpa only [batchLanguage, List.range_eq_range', Nat.add_zero, Nat.zero_mul] using
    GuardedStateAssembly.range_contract _ (fun j ↦ Ready (base + j) (time + j * 2000))
      (fun j m p ready ↦ ready_peak _ _ m p ready.1) step 0 2

theorem frame_runs (i j busy mt pt : Nat) (records : List Protocol.Record)
    (hm : mt ≤ (tailOp i j).startAt.toNs env) (hp : pt ≤ (tailOp i j).startAt.toNs env)
    (ready : Protocol.frameReady ⟨records, [], pt⟩ ((tailOp i j).startAt.toNs env)
      (.c, 2 * i + j) = true) :
    Lifetimes.run timing env [tailOp i j] (memory busy mt) =
      some (memory busy ((tailOp i j).startAt.toNs env)) ∧
    Protocol.run timing env [tailOp i j] ⟨records, [], pt⟩ =
      some ⟨records, [], (tailOp i j).startAt.toNs env⟩ := by
  simp [tailOp, rawTail, SystemGuardRead.operation, Materialize.instantiateOp,
    Materialize.literalBindings, substOp, substIdx, Lifetimes.run, Lifetimes.step,
    Lifetimes.validStep, Lifetimes.shapeOK, Lifetimes.unique, Lifetimes.validSites,
    Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.releasedKeys, Lifetimes.usedKeys, Lifetimes.advance,
    Lifetimes.available, Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK,
    Protocol.recordsOK, Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys,
    Protocol.advance, RecordBand.lenOf, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs,
    memory, timing] at hm hp ready ⊢
  exact ⟨by simp [hm], by simpa [hp] using ready⟩

def frameEvents (n i j : Nat) : List Event :=
  [⟨Materialize.envOf [("j", j), ("i", i), ("n", n)], 250 * j, rawTail⟩]

theorem frame_contract (n i j : Nat) (below : j < count i) : Contract timing env 1
    (fun events ↦ events = frameEvents n i j)
    (Ready (2 * i + 2) (ticks i + 4000 + 250 * j))
    (Ready (2 * i + 2) (ticks i + 4000 + 250 * (j + 1))) := by
  rintro m p ⟨⟨busy, mt, pt, records, rfl, rfl, hb, hm, hp, history⟩, decoded⟩ trace rfl
  have small : j < 2 := by unfold count at below; omega
  have access := frame_ready decoded (2 * i + j) (by omega)
    ((tailOp i j).startAt.toNs env) (tail_time i j).ge
  obtain ⟨ranMemory, ranProtocol⟩ := frame_runs i j busy mt pt records
    (hm.trans (tail_time i j).ge) (hp.trans (tail_time i j).ge) access
  refine ⟨{
    ops := [tailOp i j]
    reifies := Reifies.cons (bindings := [("j", j), ("i", i), ("n", n)])
      (offset := 250 * j) (op := rawTail) (by rfl) .nil
    execution := {
      memoryAfter := memory busy ((tailOp i j).startAt.toNs env)
      protocolAfter := ⟨records, [], (tailOp i j).startAt.toNs env⟩
      lifetime := ranMemory
      protocol := ranProtocol
      peakBound := Nat.le_refl _ } }, ?_⟩
  constructor
  · refine ⟨busy, _, _, records, rfl, rfl, ?_, ?_, ?_, history⟩
    · omega
    · rw [tail_time]; omega
    · rw [tail_time]; omega
  · intro key present
    obtain ⟨record, member, same, ready, finish, completed, earlier⟩ := decoded key present
    exact ⟨record, member, same, by omega, finish, completed, by omega⟩

theorem singleton_paths (items : Nat → Event) (indices : List Nat) :
    trips (fun i trace ↦ trace = [items i]) indices (indices.map items) := by
  induction indices with
  | nil => rfl
  | cons i indices ih => exact ⟨[items i], indices.map items, rfl, ih, rfl⟩

theorem tail_contract (n i : Nat) : Contract timing env 1 (tailLanguage n i)
    (Ready (2 * i + 2) (ticks i + 4000)) (Ready (2 * i + 2) (ticks (i + 1))) := by
  have loop := GuardedStateBoundedRange.range_contract
    (fun j events ↦ events = frameEvents n i j)
    (fun j ↦ Ready (2 * i + 2) (ticks i + 4000 + 250 * j))
    (fun j m p before ↦ ready_peak _ _ m p before.1) 0 (count i)
    (fun j member ↦ frame_contract n i j (List.mem_range.mp
      (by simpa only [← List.range_eq_range'] using member)))
  rintro m p before trace rfl
  have permitted : trips (fun j events ↦ events = frameEvents n i j)
      (List.range' 0 (count i)) (tailEvents n i) := by
    simpa only [← List.range_eq_range', tailEvents, frameEvents] using singleton_paths
      (fun j ↦ ⟨Materialize.envOf [("j", j), ("i", i), ("n", n)], 250 * j, rawTail⟩)
      (List.range (count i))
  obtain ⟨implementation, returned⟩ := loop m p (by simpa using before) _ permitted
  exact ⟨implementation, by simpa only [Nat.zero_add, ticks_step] using returned⟩

theorem program_contract (n : Nat) : Contract timing env 1
    (MixedSuffixAssembly.programLanguage n) (Ready 0 0) (Ready (2 * n) (ticks n)) := by
  have step (i : Nat) : Contract timing env 1
      (GuardedMixedCallAssembly.language (callLanguage n) (tailLanguage n) i)
      (Ready (2 * i) (ticks i)) (Ready (2 * (i + 1)) (ticks (i + 1))) := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      sequence_contract (batch_contract n (2 * i) (ticks i)) (tail_contract n i)
  simpa only [MixedSuffixAssembly.programLanguage, List.range_eq_range', Nat.zero_add, Nat.mul_zero]
    using GuardedStateAssembly.range_contract _ (fun i ↦ Ready (2 * i) (ticks i))
      (fun i m p before ↦ ready_peak _ _ m p before.1) step 0 n

theorem initially_ready : Ready 0 0 (Lifetimes.initial (VerifiedResources.dataInputs 1))
    (Protocol.initial []) := ⟨NestedState.initially_ready, fun key below ↦ by omega⟩

#verify_clean frame_ready
#verify_clean sense_contract
#verify_clean batch_contract
#verify_clean frame_runs
#verify_clean frame_contract
#verify_clean singleton_paths
#verify_clean tail_contract
#verify_clean program_contract
#verify_clean initially_ready
end FormalRV.Examples.GuardedInstrument.MixedSuffixState
