import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedSummary
import FormalRV.QParamSpecSys.ClosedMixedCallFamily

/-! Canonical opaque caller memory for every repetition count. The actual data allocation and
historical peak pass through every entry, return and decoder step. Private storage is reserved
for the whole call and released on return; decoder protocol/services are proved separately. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCallerMemory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes CallMemory CallMemoryClosedFamily
open Surface25Completion
open Surface25RepeatedSummary (summary actions scope)
open Surface25RepeatedSource (decodeOp)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def boundary : Nat → CallMemory.State :=
  ClosedMixedCallFamily.boundary program.env Surface25Memory.inputs summary (fun i ↦ [decodeOp i])

theorem decoder_time (i : Nat) : (decodeOp i).startAt.toNs program.env = 212175 * i + 202175 := rfl

def conditions : ClosedMixedCallFamily.Conditions timing program.env Surface25Memory.inputs
    1133 summary (fun i ↦ [decodeOp i]) (fun i ↦ 212175 * i) where
  unique := VerifiedResources.dataInputs_unique 625
  initialRoom := by change 625 ≤ 1133; omega
  scopes := scope
  room := by intro i; change 625 + 508 ≤ 1133; omega
  starts := fun _ ↦ Nat.le_refl _
  finishes := by intro i; change 212175 * i + 202175 ≤ 212175 * (i + 1); omega
  passive := by
    intro i op member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl, rfl, rfl⟩
  shape := by
    intro i op member
    obtain rfl := List.mem_singleton.mp member
    rfl
  duration := by
    intro i op member
    obtain rfl := List.mem_singleton.mp member
    rfl
  afterCall := by
    intro i op member
    obtain rfl := List.mem_singleton.mp member
    rw [decoder_time]
    exact Nat.le_refl _
  beforeNext := by
    intro i op member
    obtain rfl := List.mem_singleton.mp member
    rw [decoder_time]
    change 212175 * i + 202175 ≤ 212175 * (i + 1)
    omega
  ordered := fun _ ↦ List.pairwise_singleton _ _

theorem healthy (n : Nat) : ClosedCallerSuffix.Healthy (boundary n) :=
  ClosedMixedCallFamily.healthy program.env Surface25Memory.inputs summary (fun i ↦ [decodeOp i]) n

theorem closed (n : Nat) : Closed Surface25Memory.inputs (212175 * n) 1133 (boundary n) :=
  ClosedMixedCallFamily.closed conditions n

theorem action_count (n : Nat) : (CallMemoryIterations.actions actions n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [CallMemoryIterations.actions, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at *
      change _ + 2 = 2 * (n + 1)
      omega

theorem chunk_eq (i : Nat) : CallMemoryIterations.chunk actions i =
    [.enter (2 * i) (summary i), .leave (2 * i) (summary i), .primitive (decodeOp i)] := by
  simp [CallMemoryIterations.chunk, CallMemoryIterations.offset, action_count,
    CallMemoryIterations.indexed, actions, List.zipIdx_cons]

theorem local_order (i : Nat) : (CallMemoryIterations.chunk actions i).Pairwise
    (CallMemoryIterations.before program.env) := ClosedMixedCallFamily.local_order conditions i

theorem event_bounds (i : Nat) (event : Event) (member : event ∈ CallMemoryIterations.chunk actions i) :
    212175 * i ≤ event.time program.env ∧ event.time program.env ≤ 212175 * i + 202175 := by
  rw [chunk_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    simp only [Event.time, summary, decoder_time] <;> omega

theorem between (i j : Nat) (earlier : i < j) (a b : Event)
    (first : a ∈ CallMemoryIterations.chunk actions i)
    (second : b ∈ CallMemoryIterations.chunk actions j) : CallMemoryIterations.before program.env a b :=
  ClosedMixedCallFamily.between conditions i j earlier a b first second

theorem local_run (i : Nat) : CallMemory.run timing program.env (CallMemoryIterations.chunk actions i)
    (boundary i) = some (boundary (i + 1)) := ClosedMixedCallFamily.local_run conditions i

def memory (n : Nat) : CallMemory.Certificate timing program.env
    (CallMemoryIterations.actions actions n) Surface25Memory.inputs :=
  ClosedMixedCallFamily.certificate conditions n

theorem peak_bound (n : Nat) : (memory n).final.peak ≤ 1133 := (closed n).peak

theorem returned_keys (n : Nat) : (memory n).final.outside.live.map Lease.key =
    Surface25Memory.inputs := (closed n).keys

theorem exact_peak (n : Nat) : (memory (n + 1)).final.peak = 1133 := by
  change (ClosedMixedCallFamily.certificate conditions (n + 1)).final.peak = 1133
  rw [ClosedMixedCallFamily.peak_step]
  change max (memory n).final.peak 1133 = 1133
  exact max_eq_right (peak_bound n)

#verify_clean conditions
#verify_clean decoder_time
#verify_clean healthy
#verify_clean closed
#verify_clean action_count
#verify_clean chunk_eq
#verify_clean local_order
#verify_clean event_bounds
#verify_clean between
#verify_clean local_run
#verify_clean memory
#verify_clean peak_bound
#verify_clean returned_keys
#verify_clean exact_peak
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCallerMemory
