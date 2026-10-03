import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedServices
import FormalRV.QParamSpecSys.LifetimeReadyReference

/-! Compose actual canonical qubit-lifetime executions for every repetition count. The data
leases and their readiness pass between calls, the historical peak is preserved, and all
temporary ancillas are returned. Saved component proofs are reused without primitive replay. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedMemory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes
open Surface25Completion Surface25RepeatedProtocol
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def inputs := VerifiedResources.dataInputs 625
def ren (i : Nat) := RegisterOffset.frameRenaming (quantum i) (classical i)
def before (i : Nat) :=
  ClockTranslation.memory (212175 * i) (IdentityTransport.memory (ren i) (initial inputs))
def after (i : Nat) :=
  (Surface25RegisterFamily.scheduledExecution (quantum i) (classical i) (212175 * i)).memoryAfter

theorem mapped_keys (mapping : IdentityTransport.Renaming) (epoch : Nat) (state : Ledger) :
    (ClockTranslation.memory epoch (IdentityTransport.memory mapping state)).live.map Lease.key =
      (state.live.map Lease.key).map mapping.qubit := by
  simp only [ClockTranslation.memory, IdentityTransport.memory, List.map_map,
    Function.comp_def, ClockTranslation.lease, IdentityTransport.lease]

theorem input_renaming (i : Nat) : inputs.map (ren i).qubit = inputs := by
  simp only [inputs, VerifiedResources.dataInputs, List.map_map, Function.comp_def,
    ren, RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices, quantum,
    Nat.add_zero]

theorem before_keys (i : Nat) : (before i).live.map Lease.key = inputs := by
  rw [before, mapped_keys]
  simpa only [initial, List.map_map, Function.comp_def] using input_renaming i

theorem before_ready (i : Nat) : ∀ lease ∈ (before i).live, lease.busyUntil ≤ 212175 * i := by
  have checked : (before i).live.all (fun lease ↦ decide (lease.busyUntil ≤ 212175 * i)) = true := by
    simp [before, initial, ClockTranslation.memory, ClockTranslation.lease,
      IdentityTransport.memory, IdentityTransport.lease, List.all_map]
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem before_clock (i : Nat) : (before i).lastStart ≤ 212175 * i := by
  change 0 + 212175 * i ≤ 212175 * i
  omega

theorem before_peak (i : Nat) : (before i).peak = 625 := by rfl

theorem after_keys (i : Nat) : (after i).live.map Lease.key = inputs := by
  change (ClockTranslation.memory (212175 * i)
    (IdentityTransport.memory (ren i) Surface25Memory.memory.final.outside)).live.map Lease.key = _
  rw [mapped_keys, Surface25Memory.exact_returns]
  exact input_renaming i

theorem original_ready : ∀ lease ∈ Surface25Memory.memory.final.outside.live,
    lease.busyUntil ≤ 212175 := by
  intro lease member
  have ready := List.all_eq_true.mp Surface25StorageFacts.ready lease member
  have bound : lease.busyUntil ≤ 202175 := of_decide_eq_true ready
  omega

theorem original_clock : Surface25Memory.memory.final.outside.lastStart ≤ 212175 := by
  have clock := LifetimePassiveSuffix.run_clock Surface25LocalMemory.full_lifetime
  rw [Surface25Protocol.partition, LifetimePassiveSuffix.clockAfter, List.foldl_append] at clock
  change Surface25Memory.memory.final.outside.lastStart =
    Surface25Protocol.decoder.startAt.toNs program.env at clock
  rw [clock]
  decide +kernel

theorem after_ready (i : Nat) : ∀ lease ∈ (after i).live,
    lease.busyUntil ≤ 212175 * (i + 1) := by
  intro lease member
  change lease ∈ (Surface25Memory.memory.final.outside.live.map
    (IdentityTransport.lease (ren i))).map (ClockTranslation.lease (212175 * i)) at member
  obtain ⟨moved, present, equal⟩ := List.mem_map.mp member
  subst lease
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp present
  subst moved
  have ready := original_ready source inside
  change source.busyUntil + 212175 * i ≤ _
  omega

theorem after_clock (i : Nat) : (after i).lastStart ≤ 212175 * (i + 1) := by
  have clock := original_clock
  change Surface25Memory.memory.final.outside.lastStart + 212175 * i ≤ _
  omega

theorem after_peak (i : Nat) : (after i).peak = 1133 :=
  Surface25RegisterFamily.local_peak (quantum i) (classical i) (212175 * i)

theorem starts (i : Nat) : ∀ op ∈ body i, 212175 * i ≤ op.startAt.toNs program.env := by
  intro op member
  change op ∈ (Surface25RegisterFamily.relocated (quantum i) (classical i)).map
    (ClockTranslation.operation program.env (212175 * i)) at member
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
  exact Nat.le_add_left _ _

/-- Entry obligations mention only the returned caller ledger, never the gadget's internal steps. -/
theorem enter (i : Nat) (actual : Ledger)
    (keys : actual.live.map Lease.key = inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ 212175 * i)
    (clock : actual.lastStart ≤ 212175 * i) (low : 625 ≤ actual.peak) (high : actual.peak ≤ 1133) :
    ∃ result, Lifetimes.run timing program.env (body i) actual = some result ∧
      result.live.map Lease.key = inputs ∧
      (∀ lease ∈ result.live, lease.busyUntil ≤ 212175 * (i + 1)) ∧
      result.lastStart ≤ 212175 * (i + 1) ∧ result.peak = 1133 := by
  have localRun : Lifetimes.run timing program.env (body i) (before i) = some (after i) :=
    (Surface25RegisterFamily.scheduledExecution (quantum i) (classical i) (212175 * i)).lifetime
  obtain ⟨result, ran, same, peak, resultKeys⟩ := LifetimeReadyReference.run_ready
    (actual := actual) (inputs := inputs) localRun (starts i) (before_keys i)
    (before_ready i) (before_clock i) (by rw [before_peak]; decide +kernel)
    keys ready clock (by rw [before_peak]; exact low)
  refine ⟨result, ran, resultKeys.trans (after_keys i), ?_, ?_, ?_⟩
  · exact LifetimeReadyReference.normalized_ready same (by omega) (after_ready i)
  · exact LifetimeReadyReference.normalized_clock same (by omega) (after_clock i)
  · rw [peak, after_peak, max_eq_right high]

theorem iterations (n : Nat) : ∃ result,
    Lifetimes.run timing program.env (operations n) (initial inputs) = some result ∧
      result.live.map Lease.key = inputs ∧
      (∀ lease ∈ result.live, lease.busyUntil ≤ 212175 * n) ∧
      result.lastStart ≤ 212175 * n ∧ result.peak = if n = 0 then 625 else 1133 := by
  induction n with
  | zero =>
    refine ⟨initial inputs, rfl, ?_, ?_, Nat.le_refl _, rfl⟩
    · simp [initial, Function.comp_def]
    · intro lease member
      obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
      exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨prior, ran, keys, ready, clock, peak⟩ := ih
    have low : 625 ≤ prior.peak := by rw [peak]; split <;> decide
    have high : prior.peak ≤ 1133 := by rw [peak]; split <;> decide
    obtain ⟨result, last, keysOut, readyOut, clockOut, peakOut⟩ := enter n prior keys ready clock low high
    refine ⟨result, ?_, keysOut, readyOut, clockOut, by simpa using peakOut⟩
    unfold operations at ran ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Lifetimes.run_append, ran, Option.bind_some]
    exact last

noncomputable def ledger (n : Nat) := Classical.choose (iterations n)

theorem lifetime (n : Nat) : Lifetimes.run timing program.env (operations n) (initial inputs) =
    some (ledger n) := (Classical.choose_spec (iterations n)).1

theorem returns (n : Nat) : (ledger n).live.map Lease.key = inputs :=
  (Classical.choose_spec (iterations n)).2.1

theorem exact_peak (n : Nat) : (ledger n).peak = if n = 0 then 625 else 1133 :=
  (Classical.choose_spec (iterations n)).2.2.2.2

#verify_clean input_renaming
#verify_clean before_keys
#verify_clean before_ready
#verify_clean before_clock
#verify_clean before_peak
#verify_clean after_keys
#verify_clean original_ready
#verify_clean original_clock
#verify_clean after_ready
#verify_clean after_clock
#verify_clean after_peak
#verify_clean starts
#verify_clean enter
#verify_clean iterations
#verify_clean lifetime
#verify_clean returns
#verify_clean exact_peak
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedMemory
