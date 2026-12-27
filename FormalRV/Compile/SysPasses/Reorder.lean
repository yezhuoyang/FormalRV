import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile

/-!
# Reordering independent events: the soundness of scheduling (P6)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.6.  OCaml: `compiler/lib/qec_to_sys/sysc_schedule.ml`.

The scheduler gives every operation of a segment a start time.  It respects every *dependence*:
two operations that touch a common qubit or record with at least one write, a decode and the
reads it enables, a route and the gates it licenses, and a route and the gates of an earlier
route it would invalidate.  For a dependent pair `i` before `j` in program order it guarantees
`start i + dur i ≤ start j`, hence `start i ≤ start j`.  The machine executes by start time;
simultaneous operations are taken in program order.

`run_time_order` proves, once for any machine whose independent operations commute, that this
execution order gives exactly the program-order result: the same success or failure and the
same final state.

Instantiated with the system-call state machine (`Syscall`), it transfers the judgement `⊢wc`
from the program order the checker walks to the time order the VM observes.  Instantiated with
the quantum semantics of operations on disjoint qubits, it transfers the program's meaning.

The execution order is the insertion sort of the program positions by (start time, position),
which is exactly "by time, ties in program order".  The proof is an induction on the program:
every event the sort places before the first event `x` comes after `x` in the program and starts
strictly earlier, so it cannot depend on `x`, and it commutes past `x`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Reorder

variable {E S : Type}

/-- Run a list of events through a partial step function. -/
def runL (step : S → E → Option S) (s : S) : List E → Option S
  | [] => some s
  | e :: es => (step s e).bind (fun s' => runL step s' es)

theorem runL_append (step : S → E → Option S) (s : S) (a b : List E) :
    runL step s (a ++ b) = (runL step s a).bind (fun s' => runL step s' b) := by
  induction a generalizing s with
  | nil => simp [runL]
  | cons e es ih =>
      simp only [List.cons_append, runL]
      cases step s e <;> simp [ih]

/-- Two events commute: from every state, the two orders agree, failure included. -/
def Commute (step : S → E → Option S) (a b : E) : Prop :=
  ∀ s, runL step s [a, b] = runL step s [b, a]

/-- Moving an event to the front, past events it commutes with, keeps the result. -/
theorem runL_move_front (step : S → E → Option S) (x : E) :
    ∀ (ys zs : List E), (∀ y ∈ ys, Commute step y x) → ∀ s,
      runL step s (ys ++ x :: zs) = runL step s (x :: (ys ++ zs)) := by
  intro ys
  induction ys with
  | nil => intro zs _ s; rfl
  | cons y ys ih =>
      intro zs hc s
      have hy : Commute step y x := hc y (by simp)
      have hys : ∀ y' ∈ ys, Commute step y' x := fun y' h => hc y' (by simp [h])
      have step1 : runL step s (y :: (ys ++ x :: zs)) = runL step s (y :: x :: (ys ++ zs)) := by
        simp only [runL]
        cases step s y with
        | none => rfl
        | some s1 => simpa [runL] using ih zs hys s1
      rw [List.cons_append, step1]
      have e1 : runL step s (y :: x :: (ys ++ zs)) =
          (runL step s [y, x]).bind (fun s' => runL step s' (ys ++ zs)) := by
        rw [show y :: x :: (ys ++ zs) = [y, x] ++ (ys ++ zs) from rfl, runL_append]
      have e2 : runL step s (x :: y :: (ys ++ zs)) =
          (runL step s [x, y]).bind (fun s' => runL step s' (ys ++ zs)) := by
        rw [show x :: y :: (ys ++ zs) = [x, y] ++ (ys ++ zs) from rfl, runL_append]
      rw [e1, hy s, ← e2]
      rfl

/-- "`i` executes no later than `j`": earlier start, or the same start and earlier program position. -/
def TimeLE (start : ℕ → ℕ) (i j : ℕ) : Prop := start i < start j ∨ (start i = start j ∧ i ≤ j)

instance (start : ℕ → ℕ) : DecidableRel (TimeLE start) := fun i j => by
  unfold TimeLE; infer_instance

/-- The execution order of the program positions `l`. -/
def timeOrder (start : ℕ → ℕ) (l : List ℕ) : List ℕ := l.insertionSort (TimeLE start)

/-- Scheduling is sound: if every dependent pair keeps its order in time and independent events
commute, the time-ordered execution runs exactly as the program order does.

* `l` lists the program positions in program order (strictly increasing);
* `ev i` is the operation at position `i`, `start i` its start time;
* `dep` is the (symmetric) dependence relation. -/
theorem run_time_order (step : S → E → Option S) (ev : ℕ → E) (start : ℕ → ℕ)
    (dep : ℕ → ℕ → Prop) (hsym : ∀ i j, dep i j → dep j i)
    (hcomm : ∀ i j, ¬ dep i j → Commute step (ev i) (ev j)) :
    ∀ (l : List ℕ), l.Pairwise (· < ·) →
      (∀ i ∈ l, ∀ j ∈ l, i < j → dep i j → start i ≤ start j) →
      ∀ s, runL step s (l.map ev) = runL step s ((timeOrder start l).map ev) := by
  intro l
  induction l with
  | nil => intro _ _ s; rfl
  | cons x xs ih =>
      intro hl hdep s
      have hlt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hl).1
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
      have hdep' : ∀ i ∈ xs, ∀ j ∈ xs, i < j → dep i j → start i ≤ start j :=
        fun i hi j hj => hdep i (by simp [hi]) j (by simp [hj])
      unfold timeOrder
      rw [List.insertionSort_cons_eq_take_drop]
      set L := xs.insertionSort (TimeLE start) with hL
      set ys := L.takeWhile (fun b => ¬ TimeLE start x b)
      set zs := L.dropWhile (fun b => ¬ TimeLE start x b)
      -- every y the sort places before x is independent of x
      have hmem : ∀ y ∈ ys, y ∈ xs := by
        intro y hy
        have := (List.takeWhile_prefix _).subset hy
        exact (List.perm_insertionSort (TimeLE start) xs).subset this
      have hind : ∀ y ∈ ys, Commute step (ev y) (ev x) := by
        intro y hy
        apply hcomm
        intro hd
        have hyx : ¬ TimeLE start x y := by
          have := List.mem_takeWhile_imp hy
          simpa using this
        have hxy : x < y := hlt y (hmem y hy)
        have hle : start x ≤ start y :=
          hdep x (by simp) y (by simp [hmem y hy]) hxy (hsym y x hd)
        apply hyx
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, Nat.le_of_lt hxy⟩
      conv_rhs => rw [List.map_append, List.map_cons]
      rw [runL_move_front step (ev x) (ys.map ev) (zs.map ev)
        (by intro e he; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he; exact hind y hy) s]
      rw [← List.map_append, List.takeWhile_append_dropWhile]
      simp only [List.map_cons, runL]
      cases step s (ev x) with
      | none => rfl
      | some s1 => exact ih hxs hdep' s1

end FormalRV.Compile.SysPasses.Reorder
