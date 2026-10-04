import FormalRV.Examples.GE2021Round.RepetitionSummary
import FormalRV.QParamSpecSys.CallMemory.ClosedCallerPrimitiveSuffix

/-! All-count opaque caller memory, followed by one sized decoder. No primitive extraction
is replayed: the caller composes entry/return contracts and one passive quantum-memory step. -/
namespace FormalRV.Examples.GE2021Round.RepetitionCallerMemory
open FormalRV.System.SysProg QParamSpecSys Lifetimes CallMemory CallMemoryClosedFamily Resource
open RepetitionSummary (inputs summary scope)
open RepetitionSource (file decodeOp)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem positive (i : Nat) : (summary i).start < (summary i).finish := by
  change 353800 * i < 353800 * i + 353800
  omega

theorem separated (i j : Nat) (earlier : i < j) : (summary i).finish ≤ (summary j).start := by
  change 353800 * i + 353800 ≤ 353800 * j
  omega

theorem room (i : Nat) : inputs.length + (summary i).privateSlots ≤ 1358 := by
  change 729 + 629 ≤ 1358
  omega

def calls (n : Nat) : CallMemory.Certificate timing (file n).env
    (CallMemoryIterations.actions (body summary) n) inputs :=
  CallMemoryClosedFamily.certificate timing (file n).env inputs summary 1358 n
    (VerifiedResources.dataInputs_unique 729) (by change 729 ≤ 1358; omega)
    scope positive separated room

theorem closed (n : Nat) : Closed inputs (readyAt summary n) 1358 (calls n).final :=
  boundary_closed inputs summary 1358 (by change 729 ≤ 1358; omega) scope separated room n

theorem healthy (n : Nat) : ClosedCallerSuffix.Healthy (calls n).final := by
  change ClosedCallerSuffix.Healthy (boundary inputs summary n)
  induction n with
  | zero => exact ClosedCallerSuffix.initial_healthy inputs
  | succ n ih => exact ClosedCallerSuffix.returned_healthy ih (summary n)

theorem exact_peak (n : Nat) (nonzero : 0 < n) : (calls n).final.peak = 1358 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt nonzero)
  change max (calls i).final.peak ((calls i).final.outside.live.length + 629) = 1358
  rw [input_length (closed i)]
  change max (calls i).final.peak 1358 = 1358
  exact max_eq_right (closed i).peak

theorem ordered (n : Nat) : (CallMemoryIterations.indexed 0
    (CallMemoryIterations.actions (body summary) n)).Pairwise
      (CallMemoryIterations.before (file n).env) := by
  rw [CallMemoryIterations.indexed_iterations]
  exact CallMemoryIterations.chunks_ordered _ _ _
    (fun i _ ↦ local_order _ summary i (positive i))
    (fun i j earlier _ a ha b hb ↦ between _ summary i j (positive i) (positive j)
      (separated i j earlier) a b ha hb)

theorem decoder_time (n : Nat) : (decodeOp n).startAt.toNs (file n).env = 353800 * n := by
  change 0 + 353800 * n = _
  omega

theorem after_events (n : Nat) : ∀ event ∈ CallMemoryIterations.indexed 0
    (CallMemoryIterations.actions (body summary) n),
      CallMemoryIterations.before (file n).env event (.primitive (decodeOp n)) := by
  rw [CallMemoryIterations.indexed_iterations]
  intro event member
  obtain ⟨i, present, inside⟩ := List.mem_flatMap.mp member
  have prior := List.mem_range.mp present
  rw [chunk_eq] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl <;>
    simp only [CallMemoryIterations.before, Event.time, Event.rank,
      decoder_time, RepetitionSummary.summary] <;> (first | omega | (split_ifs <;> omega))

theorem decoder_later (n : Nat) : (calls n).final.outside.lastStart ≤
    (decodeOp n).startAt.toNs (file n).env := by
  rw [decoder_time]
  apply (closed n).clock.trans
  cases n with
  | zero => exact Nat.le_refl _
  | succ i => change 353800 * i + 353800 ≤ 353800 * (i + 1); omega

def memory (n : Nat) : CallMemory.Certificate timing (file n).env
    (CallMemoryIterations.actions (body summary) n ++ [.primitive (decodeOp n)]) inputs :=
  ClosedCallerPrimitiveSuffix.certificate (calls n) (decodeOp n) (ordered n) (after_events n)
    (healthy n) ⟨rfl, rfl, rfl, rfl⟩ (by rfl) (decoder_later n) (by
      change decide (0 < 12000 + _) = true
      exact decide_eq_true (by omega))

theorem memory_peak (n : Nat) (nonzero : 0 < n) : (memory n).final.peak = 1358 :=
  exact_peak n nonzero

theorem returned_keys (n : Nat) : (memory n).final.outside.live.map Lease.key = inputs :=
  (closed n).keys

#verify_clean positive
#verify_clean separated
#verify_clean calls
#verify_clean closed
#verify_clean healthy
#verify_clean exact_peak
#verify_clean ordered
#verify_clean decoder_time
#verify_clean after_events
#verify_clean decoder_later
#verify_clean memory
#verify_clean memory_peak
#verify_clean returned_keys
end FormalRV.Examples.GE2021Round.RepetitionCallerMemory
