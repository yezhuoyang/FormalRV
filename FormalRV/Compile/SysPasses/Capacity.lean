import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Sublists

/-!
# Machine capacities are respected at every instant (P6, obligation 5)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.6.  OCaml: `compiler/lib/qec_to_sys/sysc_schedule.ml`
(`fits`, `commit`: the scheduler places an operation only where every service stays within the
machine over its whole interval).

A service (parallel gates, decoders, factories, a bandwidth, route bundles, live ancillas) is a
demand per timed operation, active on `[start, start + dur)`.  The checker `capOK` compares the
load with the capacity only at the operations' start times — a finite check.  `capOK_sound`
proves it bounds the load at every instant: whatever operations are active at `τ` are all active
at the latest start among them.

At the scale of loops and calls the scheduler composes these per-segment facts: loop trips do not
overlap (the period bounds the trip), and calls, loops and guards are barriers, so a program's
peak is the maximum of its segments' peaks and its callees' declared peaks.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Capacity

/-- A timed operation's use of one service. -/
structure TOp where
  start : ℕ
  dur : ℕ
  demand : ℕ

/-- `o` runs at time `τ`. -/
def active (o : TOp) (τ : ℕ) : Prop := o.start ≤ τ ∧ τ < o.start + o.dur

instance (o : TOp) (τ : ℕ) : Decidable (active o τ) := by unfold active; infer_instance

/-- The load at time `τ`: the demands of the operations running then. -/
def load (ops : List TOp) (τ : ℕ) : ℕ :=
  ((ops.filter (fun o => decide (active o τ))).map TOp.demand).sum

/-- The finite check: the load at every start time is within the capacity. -/
def capOK (ops : List TOp) (cap : ℕ) : Bool := ops.all (fun o => decide (load ops o.start ≤ cap))

theorem load_mono (ops : List TOp) (τ σ : ℕ) (h : ∀ o ∈ ops, active o τ → active o σ) :
    load ops τ ≤ load ops σ := by
  induction ops with
  | nil => simp [load]
  | cons x xs ih =>
      have ih' := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
      have hx := h x List.mem_cons_self
      unfold load at ih' ⊢
      by_cases hτ : active x τ
      · simp only [List.filter_cons, decide_eq_true hτ, decide_eq_true (hx hτ), ite_true,
          List.map_cons, List.sum_cons]
        omega
      · by_cases hσ : active x σ
        · simp only [List.filter_cons, decide_eq_false hτ, decide_eq_true hσ, ite_true,
            List.map_cons, List.sum_cons]
          simp only [Bool.false_eq_true, ite_false]
          omega
        · simp only [List.filter_cons, decide_eq_false hτ, decide_eq_false hσ,
            Bool.false_eq_true, ite_false]
          exact ih'

/-- A nonempty list has an operation with the latest start. -/
theorem exists_latest (l : List TOp) (h : l ≠ []) : ∃ m ∈ l, ∀ o ∈ l, o.start ≤ m.start := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
      by_cases hxs : xs = []
      · subst hxs; exact ⟨x, by simp, fun o ho => by simp at ho; subst ho; exact le_refl _⟩
      · obtain ⟨m, hm, hmax⟩ := ih hxs
        by_cases hc : x.start ≤ m.start
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hc
          · exact hmax o ho
        · refine ⟨x, List.mem_cons_self, fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact le_refl _
          · have := hmax o ho; omega

/-- The capacity check at the start times bounds the load at every instant. -/
theorem capOK_sound (ops : List TOp) (cap : ℕ) (hok : capOK ops cap = true) (τ : ℕ) :
    load ops τ ≤ cap := by
  -- the operations running at τ
  set act := ops.filter (fun o => decide (active o τ)) with hact
  by_cases hne : act = []
  · simp [load, ← hact, hne]
  · -- the latest start among them
    obtain ⟨m, hm, hmax⟩ := exists_latest act hne
    have hmops : m ∈ ops := (List.mem_filter.mp hm).1
    have hmact : active m τ := by simpa using (List.mem_filter.mp hm).2
    have hmono : load ops τ ≤ load ops m.start := by
      apply load_mono
      intro o ho hoτ
      have hoact : o ∈ act := List.mem_filter.mpr ⟨ho, by simpa using hoτ⟩
      have := hmax o hoact
      exact ⟨this, by unfold active at hoτ hmact; omega⟩
    have hcap : load ops m.start ≤ cap := by
      have := List.all_eq_true.mp hok m hmops
      simpa using this
    exact le_trans hmono hcap

end FormalRV.Compile.SysPasses.Capacity
