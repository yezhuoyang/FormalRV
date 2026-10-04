import FormalRV.Examples.GE2021PreparationShared.CallerTrace
import FormalRV.QParamSpecSys.Public.PublicClosedProtocol

/-! Compose the actual two calls using their public record effects. Previous decoded
records survive gates, releases and the next call; fresh syndrome bands stay explicit. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerProtocol
open FormalRV.System.SysProg QParamSpecSys Protocol PublicProtocolContract CallerSource
open EncoderInput (env)
open RelocatedOperations (atEpoch)
set_option autoImplicit false
set_option Elab.async false

def keys (base : Nat) := PreparationProtocol.keys base 19656

theorem outputs (abase sbase : Nat) :
    PublicProtocolContract.outputs (RetainedRelocation.declaration abase sbase) env =
      keys sbase := by
  change recordKeys env (RetainedInput.declaration.writes.map
    (RegisterOffset.band env (RetainedRelocation.classical sbase))) = _
  rw [RegisterOffset.record_keys env (RetainedRelocation.quantum abase)
    (RetainedRelocation.classical sbase)]
  change (PublicProtocolContract.outputs RetainedInput.declaration env).map _ = _
  rw [RetainedRecords.outputs_range]
  simp [keys, PreparationProtocol.keys, RegisterOffset.frameRenaming,
    IdentityTransport.Renaming.ofIndices, RetainedRelocation.classical, List.map_map,
    Nat.add_comm]

theorem nonempty (abase sbase epoch : Nat) : atEpoch abase sbase epoch ≠ [] := by
  intro empty
  have work := RelocatedResources.routing_work abase sbase epoch
  rw [empty] at work
  contradiction

theorem prepare (abase sbase epoch : Nat) (before : State)
    (apart : ∀ record ∈ before.records, record.key ∉ keys sbase)
    (clock : before.lastStart ≤ epoch) (closed : complete before = true) :
    ∃ after, run Input.timing env (atEpoch abase sbase epoch) before = some after ∧
      (after.records.map Record.key).Perm (before.records.map Record.key ++ keys sbase) ∧
      complete after = true ∧ after.lastStart ≤ epoch+11396320 := by
  have separate : Apart (RetainedRelocation.declaration abase sbase) env before := by
    intro record member
    change record.key ∉ [] ++ PublicProtocolContract.outputs
      (RetainedRelocation.declaration abase sbase) env
    simpa only [List.nil_append, outputs] using apart record member
  have result := PublicClosedProtocol.call (RelocatedResources.protocol abase sbase epoch)
    (by rfl) (by rfl) (nonempty abase sbase epoch) before separate clock closed
  simpa only [outputs] using result

theorem tail (base epoch : Nat) (before : State) (clock : before.lastStart ≤ epoch) :
    ∃ after, run Input.timing env [gate base epoch, release base (epoch+40)] before =
      some after ∧ after.records = before.records ∧ after.lastStart = epoch+40 := by
  let middle := advance Input.timing env before (gate base epoch)
  have first : step Input.timing env before (gate base epoch) = some middle := by
    simp [step, validStep, routeOK, recordsOK, bandsValid, recordKeys, gate,
      callTime, Time.toNs, nexpr_eval, clock,
      middle]
  have second : step Input.timing env middle (release base (epoch+40)) =
      some (advance Input.timing env middle (release base (epoch+40))) := by
    simp [step, validStep, routeOK, recordsOK, bandsValid, recordKeys, release, middle,
      advance, gate, callTime, Time.toNs, nexpr_eval]
  refine ⟨advance Input.timing env middle (release base (epoch+40)), ?_, ?_, rfl⟩
  · simp only [run, first, second, Option.bind_some]
  · simp only [advance, middle, gate, release, recordKeys, List.flatMap_nil,
      List.map_nil, List.append_nil]

theorem separate : List.Disjoint (keys 13) (keys 40000) := by
  intro key first second
  obtain ⟨i, inside, same⟩ := List.mem_map.mp first
  obtain ⟨j, _, equal⟩ := List.mem_map.mp second
  have indices := congrArg Prod.snd (same.trans equal.symm)
  have limit := List.mem_range.mp inside
  change 13+i = 40000+j at indices
  omega

theorem execution : ∃ after,
    run Input.timing env CallerTrace.operations (initial []) = some after ∧
      complete after = true ∧ after.lastStart = 22792727 := by
  obtain ⟨first, firstRun, firstKeys, firstClosed, firstClock⟩ :=
    prepare 17 13 7 (initial []) (by simp [initial]) (by decide) (by rfl)
  obtain ⟨released, releaseRun, releaseRecords, releaseClock⟩ :=
    tail 17 11396327 first firstClock
  have releaseClosed : complete released = true := by
    simpa only [complete, releaseRecords] using firstClosed
  have apart : ∀ record ∈ released.records, record.key ∉ keys 40000 := by
    intro record member
    rw [releaseRecords] at member
    have old := firstKeys.mem_iff.mp (List.mem_map.mpr ⟨record, member, rfl⟩)
    exact separate (by simpa only [initial, List.map_nil, List.nil_append] using old)
  obtain ⟨second, secondRun, _, secondClosed, secondClock⟩ :=
    prepare 30000 40000 11396367 released apart releaseClock.le releaseClosed
  obtain ⟨final, finalRun, finalRecords, finalClock⟩ :=
    tail 30000 22792687 second secondClock
  refine ⟨final, ?_, ?_, finalClock⟩
  · change run Input.timing env (atEpoch 17 13 7 ++
      ([gate 17 11396327, release 17 11396367] ++
        (atEpoch 30000 40000 11396367 ++
          [gate 30000 22792687, release 30000 22792727]))) (initial []) = _
    exact PublicProtocolContract.sequence firstRun
      (PublicProtocolContract.sequence releaseRun
        (PublicProtocolContract.sequence secondRun finalRun))
  · simpa only [complete, finalRecords] using secondClosed

#verify_clean outputs
#verify_clean nonempty
#verify_clean prepare
#verify_clean tail
#verify_clean separate
#verify_clean execution
end FormalRV.Examples.GE2021PreparationShared.CallerProtocol
