import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A unit's declared span bounds its execution (checker C6, spans)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8.  OCaml: `Declared_spans.c6_span`, `c6_spans`.

A unit at one parameter point, as the listing times it: an operation at its start time with its
duration; a loop of `n` trips every `per`; a loop with a declared trip clock, trip `k` starting
at the sum of the steps before it; a call at its time, with the callee's own execution and the
span the caller charges for it.  Times inside a loop or call are relative to the trip's or the
call's start.  `ends` lists when every executed operation ends.

The checker computes `bound`, the latest end it charges, and its side conditions `Ok`: each
trip of a clocked loop ends within its step, and each callee ends within the span its call
charges.  `ends_le_bound`: under the side conditions every operation ends by the bound.

A self-recursive unit needs nothing more here: at one parameter point the program is the
finite tree of its calls, and the callee of a self call is the unit one rank lower.  The OCaml
checker proves the call condition for every rank at once, from a closed form S (every call
passes S at its arguments, and the body ends by S at the formals); instantiated at the ranks
of one execution, that is `Ok` of each call node.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Spans

open Finset

/-- A unit at one parameter point. -/
inductive Prog where
  | skip
  | op (t d : ℕ)
  | seq (a b : Prog)
  | loop (n per : ℕ) (body : Prog)
  | clocked (n : ℕ) (step : ℕ → ℕ) (body : ℕ → Prog)
  | call (t s : ℕ) (callee : Prog)

/-- When each executed operation ends, relative to the unit's start. -/
def ends : Prog → List ℕ
  | .skip => []
  | .op t d => [t + d]
  | .seq a b => ends a ++ ends b
  | .loop n per b => (List.range n).flatMap (fun k => (ends b).map (· + k * per))
  | .clocked n step b =>
      (List.range n).flatMap (fun k => (ends (b k)).map (· + ∑ j ∈ range k, step j))
  | .call t _ q => (ends q).map (t + ·)

/-- The latest end the checker charges. -/
def bound : Prog → ℕ
  | .skip => 0
  | .op t d => t + d
  | .seq a b => max (bound a) (bound b)
  | .loop n per b => if n = 0 then 0 else (n - 1) * per + bound b
  | .clocked n step _ => ∑ j ∈ range n, step j
  | .call t s _ => t + s

/-- The checker's side conditions: every trip of a clocked loop within its step, every callee
within the span its call charges. -/
def Ok : Prog → Prop
  | .skip => True
  | .op _ _ => True
  | .seq a b => Ok a ∧ Ok b
  | .loop _ _ b => Ok b
  | .clocked n step b => ∀ k < n, Ok (b k) ∧ ∀ e ∈ ends (b k), e ≤ step k
  | .call _ s q => Ok q ∧ ∀ e ∈ ends q, e ≤ s

/-- A trip clock: the steps before trip `k`, plus trip `k`'s own, are at most all `n` steps. -/
theorem clock_prefix (step : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    step k + ∑ j ∈ range k, step j ≤ ∑ j ∈ range n, step j := by
  rw [add_comm, ← sum_range_succ]
  exact sum_le_sum_of_subset (range_mono (by omega))

/-- Under the checker's side conditions, every executed operation ends by the bound. -/
theorem ends_le_bound : (p : Prog) → Ok p → ∀ e ∈ ends p, e ≤ bound p
  | .skip, _, e, he => by simp [ends] at he
  | .op t d, _, e, he => by simp [ends] at he; simp [bound, he]
  | .seq a b, ⟨ha, hb⟩, e, he => by
      simp only [ends, List.mem_append] at he
      simp only [bound]
      rcases he with he | he
      · exact le_max_of_le_left (ends_le_bound a ha e he)
      · exact le_max_of_le_right (ends_le_bound b hb e he)
  | .loop n per b, hb, e, he => by
      simp only [ends, List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨k, hk, x, hx, rfl⟩ := he
      have h1 := ends_le_bound b hb x hx
      have hn : n ≠ 0 := by omega
      simp only [bound, hn, ite_false]
      have : k * per ≤ (n - 1) * per := Nat.mul_le_mul_right per (by omega)
      omega
  | .clocked n step b, h, e, he => by
      simp only [ends, List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨k, hk, x, hx, rfl⟩ := he
      have hfit := (h k hk).2 x hx
      have := clock_prefix step hk
      simp only [bound]
      omega
  | .call t s q, ⟨_, hq⟩, e, he => by
      simp only [ends, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      have := hq x hx
      simp only [bound]
      omega

/-- The unit check: a body whose bound is within the declared span, under the side
conditions, ends every operation within that span.  This is what a call node's `Ok` asks of
its callee. -/
theorem within_span (p : Prog) (span : ℕ) (hok : Ok p) (hb : bound p ≤ span) :
    ∀ e ∈ ends p, e ≤ span :=
  fun e he => (ends_le_bound p hok e he).trans hb

end FormalRV.Compile.SysPasses.Spans
