import FormalRV.QParamSpecSys.CallMemory.ClosedCallerSuffix
import FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly

/-! Assemble repeated opaque calls with variable-length passive system-call suffixes.
Each local scope proves its own borrowed identities and private reservation. The canonical
event numbering, stable order, memory execution and retained peak are derived here. Physical
protocol, service capacity and source-linkage certificates remain separate obligations. -/
namespace FormalRV.QParamSpecSys.ClosedMixedCallFamily
open FormalRV.System.SysProg CallMemory Lifetimes CallMemoryClosedFamily
set_option autoImplicit false

def actions (summaries : Nat → Summary) (suffixes : Nat → List SysOp) (i : Nat) : List Action :=
  .call (summaries i) :: (suffixes i).map Action.primitive

def boundary (env : String → Nat) (inputs : List Key) (summaries : Nat → Summary)
    (suffixes : Nat → List SysOp) : Nat → CallMemory.State
  | 0 => CallMemory.initial inputs
  | i + 1 => ClosedCallerSuffix.after env
      (returned (boundary env inputs summaries suffixes i) (summaries i)) (suffixes i)

structure Conditions (timing : SysParams) (env : String → Nat) (inputs : List Key)
    (bound : Nat) (summaries : Nat → Summary) (suffixes : Nat → List SysOp)
    (ticks : Nat → Nat) : Prop where
  unique : Lifetimes.unique inputs = true
  initialRoom : inputs.length ≤ bound
  scopes : ∀ i, Scope inputs (summaries i)
  room : ∀ i, inputs.length + (summaries i).privateSlots ≤ bound
  starts : ∀ i, ticks i ≤ (summaries i).start
  finishes : ∀ i, (summaries i).finish ≤ ticks (i + 1)
  passive : ∀ i op, op ∈ suffixes i → LifetimePassiveSuffix.emptyFootprint env op
  shape : ∀ i op, op ∈ suffixes i → shapeOK env op = true
  duration : ∀ i op, op ∈ suffixes i → (match op.kind with
    | .releaseAncilla _ => true | _ => decide (0 < opHoldNsAt timing env op.kind)) = true
  afterCall : ∀ i op, op ∈ suffixes i → (summaries i).finish ≤ op.startAt.toNs env
  beforeNext : ∀ i op, op ∈ suffixes i → op.startAt.toNs env ≤ ticks (i + 1)
  ordered : ∀ i, (suffixes i).Pairwise (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env)

theorem indexed_primitives (base : Nat) (ops : List SysOp) :
    CallMemoryIterations.indexed base (ops.map Action.primitive) = ops.map Event.primitive := by
  induction ops generalizing base with
  | nil => rfl
  | cons op ops ih =>
      simpa only [List.map_cons, CallMemoryIterations.indexed, List.zipIdx_cons,
        List.flatMap_cons, List.singleton_append] using congrArg (Event.primitive op :: ·) (ih (base + 1))

theorem chunk_eq (summaries : Nat → Summary) (suffixes : Nat → List SysOp) (i : Nat) :
    CallMemoryIterations.chunk (actions summaries suffixes) i =
      [.enter (CallMemoryIterations.offset (actions summaries suffixes) i) (summaries i),
       .leave (CallMemoryIterations.offset (actions summaries suffixes) i) (summaries i)] ++
        (suffixes i).map Event.primitive := by
  change CallMemoryIterations.indexed _ ([Action.call (summaries i)] ++
    (suffixes i).map Action.primitive) = _
  rw [CallMemoryIterations.indexed_append, indexed_primitives]
  rfl

theorem rank_le (event : Event) : event.rank ≤ 1 := by
  cases event with
  | primitive _ => exact Nat.le_refl _
  | enter _ _ => exact Nat.le_refl _
  | leave _ summary =>
      change (if summary.start < summary.finish then 0 else 1) ≤ 1
      split <;> omega

theorem before_rank_one (env : String → Nat) (a b : Event)
    (time : a.time env ≤ b.time env) (rank : b.rank = 1) : CallMemoryIterations.before env a b := by
  rcases lt_or_eq_of_le time with earlier | same
  · exact Or.inl earlier
  · exact Or.inr ⟨same, rank ▸ rank_le a⟩

variable {timing : SysParams} {env : String → Nat} {inputs : List Key} {bound : Nat}
  {summaries : Nat → Summary} {suffixes : Nat → List SysOp} {ticks : Nat → Nat}

theorem tick_mono (conditions : Conditions timing env inputs bound summaries suffixes ticks) :
    Monotone ticks := monotone_nat_of_le_succ fun i ↦
  (conditions.starts i).trans ((interval (conditions.scopes i)).trans (conditions.finishes i))

theorem healthy (env : String → Nat) (inputs : List Key) (summaries : Nat → Summary)
    (suffixes : Nat → List SysOp) (n : Nat) :
    ClosedCallerSuffix.Healthy (boundary env inputs summaries suffixes n) := by
  induction n with
  | zero => exact ClosedCallerSuffix.initial_healthy inputs
  | succ i ih =>
      exact ClosedCallerSuffix.healthy_after env (suffixes i)
        (ClosedCallerSuffix.returned_healthy ih (summaries i))

theorem closed (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    Closed inputs (ticks n) bound (boundary env inputs summaries suffixes n) := by
  induction n with
  | zero =>
      exact ClosedCallerSuffix.closed_after env (initial_closed inputs bound conditions.initialRoom)
        [] (ticks 0) (Nat.zero_le _) (by simp)
  | succ i ih =>
      exact ClosedCallerSuffix.closed_after env
        (returned_closed ih (conditions.scopes i) (conditions.starts i) (conditions.room i))
        (suffixes i) (ticks (i + 1)) (conditions.finishes i) (conditions.beforeNext i)

theorem local_order (conditions : Conditions timing env inputs bound summaries suffixes ticks) (i : Nat) :
    (CallMemoryIterations.chunk (actions summaries suffixes) i).Pairwise
      (CallMemoryIterations.before env) := by
  rw [chunk_eq]
  apply List.pairwise_cons.mpr
  constructor
  · intro event member
    rcases List.mem_cons.mp member with same | tail
    · subst event
      by_cases positive : (summaries i).start < (summaries i).finish
      · exact Or.inl positive
      · exact before_rank_one env _ _ (interval (conditions.scopes i))
          (by simp only [Event.rank, if_neg positive])
    · obtain ⟨op, present, rfl⟩ := List.mem_map.mp tail
      exact before_rank_one env _ _ ((interval (conditions.scopes i)).trans
        (conditions.afterCall i op present)) rfl
  · apply List.pairwise_cons.mpr
    constructor
    · intro event member
      obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
      exact before_rank_one env _ _ (conditions.afterCall i op present) rfl
    · change ((suffixes i).map Event.primitive).Pairwise (CallMemoryIterations.before env)
      rw [List.pairwise_map]
      exact (conditions.ordered i).imp fun order ↦ before_rank_one env _ _ order rfl

theorem event_bounds (conditions : Conditions timing env inputs bound summaries suffixes ticks)
    (i : Nat) (event : Event) (member : event ∈ CallMemoryIterations.chunk (actions summaries suffixes) i) :
    ticks i ≤ event.time env ∧ event.time env ≤ ticks (i + 1) := by
  rw [chunk_eq] at member
  rcases List.mem_append.mp member with call | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at call
    rcases call with rfl | rfl
    · exact ⟨conditions.starts i, (interval (conditions.scopes i)).trans (conditions.finishes i)⟩
    · exact ⟨(conditions.starts i).trans (interval (conditions.scopes i)), conditions.finishes i⟩
  · obtain ⟨op, present, rfl⟩ := List.mem_map.mp tail
    exact ⟨(conditions.starts i).trans ((interval (conditions.scopes i)).trans
      (conditions.afterCall i op present)), conditions.beforeNext i op present⟩

theorem between (conditions : Conditions timing env inputs bound summaries suffixes ticks)
    (i j : Nat) (earlier : i < j) (a b : Event)
    (first : a ∈ CallMemoryIterations.chunk (actions summaries suffixes) i)
    (second : b ∈ CallMemoryIterations.chunk (actions summaries suffixes) j) :
    CallMemoryIterations.before env a b := by
  have beforeStart : a.time env ≤ (summaries j).start :=
    (event_bounds conditions i a first).2.trans
      ((tick_mono conditions (Nat.succ_le_of_lt earlier)).trans (conditions.starts j))
  rw [chunk_eq] at second
  rcases List.mem_append.mp second with call | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at call
    rcases call with rfl | rfl
    · exact before_rank_one env _ _ beforeStart rfl
    · by_cases positive : (summaries j).start < (summaries j).finish
      · exact Or.inl (beforeStart.trans_lt positive)
      · exact before_rank_one env _ _ (beforeStart.trans (interval (conditions.scopes j)))
          (by simp only [Event.rank, if_neg positive])
  · obtain ⟨op, present, rfl⟩ := List.mem_map.mp tail
    exact before_rank_one env _ _ (beforeStart.trans ((interval (conditions.scopes j)).trans
      (conditions.afterCall j op present))) rfl

theorem local_run (conditions : Conditions timing env inputs bound summaries suffixes ticks) (i : Nat) :
    CallMemory.run timing env (CallMemoryIterations.chunk (actions summaries suffixes) i)
      (boundary env inputs summaries suffixes i) = some (boundary env inputs summaries suffixes (i + 1)) := by
  rw [chunk_eq]
  exact CallMemoryAssembly.executed_append timing env _ _
    (boundary env inputs summaries suffixes i)
    (returned (boundary env inputs summaries suffixes i) (summaries i))
    (boundary env inputs summaries suffixes (i + 1))
    (roundtrip timing env _ (closed conditions i) (conditions.scopes i) (conditions.starts i))
    (ClosedCallerSuffix.run (suffixes i) rfl
      (ClosedCallerSuffix.returned_healthy (healthy env inputs summaries suffixes i) (summaries i))
      (conditions.passive i) (conditions.shape i) (conditions.duration i)
      (conditions.afterCall i) (conditions.ordered i))

def certificate (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    CallMemory.Certificate timing env (CallMemoryIterations.actions (actions summaries suffixes) n)
      inputs := CallMemoryIterations.certificate timing env (actions summaries suffixes)
    (boundary env inputs summaries suffixes) inputs n rfl conditions.unique (closed conditions n).frames
    (fun i _ ↦ local_order conditions i)
    (fun i j earlier _ a first b second ↦ between conditions i j earlier a b first second)
    (fun i _ ↦ local_run conditions i)

theorem peak_bound (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    (certificate conditions n).final.peak ≤ bound := (closed conditions n).peak

theorem returned_keys (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    (certificate conditions n).final.outside.live.map Lease.key = inputs := (closed conditions n).keys

theorem peak_step (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    (certificate conditions (n + 1)).final.peak =
      max (certificate conditions n).final.peak (inputs.length + (summaries n).privateSlots) := by
  have unchanged := (ClosedCallerSuffix.unchanged env
    (returned (boundary env inputs summaries suffixes n) (summaries n)) (suffixes n)).2.2.2
  change (ClosedCallerSuffix.after env
    (returned (boundary env inputs summaries suffixes n) (summaries n)) (suffixes n)).peak = _
  rw [unchanged]
  change max (boundary env inputs summaries suffixes n).peak
    ((boundary env inputs summaries suffixes n).outside.live.length + (summaries n).privateSlots) = _
  rw [input_length (closed conditions n)]
  rfl

theorem peak_fold (conditions : Conditions timing env inputs bound summaries suffixes ticks) (n : Nat) :
    (certificate conditions n).final.peak = (List.range n).foldl
      (fun peak i ↦ max peak (inputs.length + (summaries i).privateSlots)) inputs.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [peak_step, ih, List.range_succ, List.foldl_append]
      rfl

#verify_clean indexed_primitives
#verify_clean chunk_eq
#verify_clean rank_le
#verify_clean before_rank_one
#verify_clean tick_mono
#verify_clean healthy
#verify_clean closed
#verify_clean local_order
#verify_clean event_bounds
#verify_clean between
#verify_clean local_run
#verify_clean certificate
#verify_clean peak_bound
#verify_clean returned_keys
#verify_clean peak_step
#verify_clean peak_fold
end FormalRV.QParamSpecSys.ClosedMixedCallFamily
