import FormalRV.Core.Symbolic.NExpr
import Mathlib.Tactic

/-!
# An index expression that never decreases in a loop index (checker C6, spans: trip fits)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8.  OCaml: `Trip_order.nondecreasing`.

The span check compares the end of every trip of a loop with the loop's step.  When the end
depends on the loop index `v` through a table (a rotation's synthesised length), the prover
cannot compare the two directly.  The check then uses a syntactic test: if the end never
decreases in `v`, its value at any trip is at most its value at the last trip `hi - 1`, and
that one value is compared with the step.

`nondecreasing_sound`: the test is sound for the shared evaluator `NExpr.eval`.  The OCaml
expression type has one more constructor, the bounded sum `Σ w < n . b`, which has no index
image; `sumBelow_mono` is its case (a sum over at least as many terms, each at least the
other's).
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Monotone

open FormalRV.Core.Symbolic

/-- `v` occurs in the expression. -/
def mentions (v : String) : NExpr → Bool
  | .var s => s == v
  | .lit _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => mentions v a || mentions v b
  | .idx _ i => mentions v i
  | .ifLt x y a b => mentions v x || mentions v y || mentions v a || mentions v b
  | .tableMax _ b => mentions v b
  | .recBand lo hi st => mentions v lo || mentions v hi || mentions v st

/-- The syntactic test: sums, products, the left of a truncated subtraction, a numerator, a base
under a fixed exponent, an exponent over a literal base `≥ 1`, the bound of a prefix maximum. -/
def nondecreasing (v : String) : NExpr → Bool
  | .var _ => true
  | .lit _ => true
  | .add a b => nondecreasing v a && nondecreasing v b
  | .mul a b => nondecreasing v a && nondecreasing v b
  | .sub a b => nondecreasing v a && !mentions v b
  | .div a b => nondecreasing v a && !mentions v b
  | .pow a b =>
      (!mentions v b && nondecreasing v a)
      || (match a with | .lit k => decide (1 ≤ k) && nondecreasing v b | _ => false)
  | .tableMax _ b => nondecreasing v b
  | e => !mentions v e

/-- An expression that does not mention `v` does not read it. -/
theorem eval_update_of_not_mentions (env : Env) (aenv : ArrEnv) (v : String) (n : ℕ) :
    (e : NExpr) → mentions v e = false →
      e.eval (Env.update env v n) aenv = e.eval env aenv
  | .var s, h => by
      simp only [mentions, beq_eq_false_iff_ne, ne_eq] at h
      simp [NExpr.eval, Env.update, h]
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [mentions, Bool.or_eq_false_iff] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v n a h.1,
        eval_update_of_not_mentions env aenv v n b h.2]
  | .idx _ i, h => by
      simp only [mentions] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v n i h]
  | .ifLt x y a b, h => by
      simp only [mentions, Bool.or_eq_false_iff] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v n x h.1.1.1,
        eval_update_of_not_mentions env aenv v n y h.1.1.2,
        eval_update_of_not_mentions env aenv v n a h.1.2,
        eval_update_of_not_mentions env aenv v n b h.2]
  | .tableMax _ b, h => by
      simp only [mentions] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v n b h]
  | .recBand lo hi st, h => by
      simp only [mentions, Bool.or_eq_false_iff] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v n lo h.1.1,
        eval_update_of_not_mentions env aenv v n hi h.1.2,
        eval_update_of_not_mentions env aenv v n st h.2]

/-- A prefix maximum does not decrease when its bound grows. -/
theorem tableMaximum_mono (t : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    tableMaximum t a ≤ tableMaximum t b := by
  induction b with
  | zero => simp_all
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h1 | h1
      · exact le_trans (ih (by omega)) (by simp [tableMaximum])
      · have : a = b + 1 := by omega
        subst this; exact le_refl _

/-- The bounded sum's case: at least as many terms, each at least the other's. -/
theorem sumBelow_mono (f g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (hfg : ∀ k < a, f k ≤ g k) :
    sumBelow f a ≤ sumBelow g b := by
  have h1 : sumBelow f a ≤ sumBelow g a := by
    induction a with
    | zero => simp [sumBelow]
    | succ a ih =>
        simp only [sumBelow]
        exact Nat.add_le_add (ih (by omega) (fun k hk => hfg k (by omega))) (hfg a (by omega))
  have h2 : sumBelow g a ≤ sumBelow g b := by
    induction b with
    | zero => simp_all
    | succ b ih =>
        rcases Nat.lt_or_ge a (b + 1) with h | h
        · exact le_trans (ih (by omega)) (by simp [sumBelow])
        · have : a = b + 1 := by omega
          subst this; exact le_refl _
  exact le_trans h1 h2

/-- The test is sound: an accepted expression does not decrease when the index grows. -/
theorem nondecreasing_sound (env : Env) (aenv : ArrEnv) (v : String) {n n' : ℕ} (hn : n ≤ n') :
    (e : NExpr) → nondecreasing v e = true →
      e.eval (Env.update env v n) aenv ≤ e.eval (Env.update env v n') aenv
  | .var s, _ => by
      by_cases h : s = v <;> simp [NExpr.eval, Env.update, h, hn]
  | .lit _, _ => le_refl _
  | .add a b, h => by
      simp only [nondecreasing, Bool.and_eq_true] at h
      exact Nat.add_le_add (nondecreasing_sound env aenv v hn a h.1)
        (nondecreasing_sound env aenv v hn b h.2)
  | .mul a b, h => by
      simp only [nondecreasing, Bool.and_eq_true] at h
      exact Nat.mul_le_mul (nondecreasing_sound env aenv v hn a h.1)
        (nondecreasing_sound env aenv v hn b h.2)
  | .sub a b, h => by
      simp only [nondecreasing, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v _ b h.2]
      exact Nat.sub_le_sub_right (nondecreasing_sound env aenv v hn a h.1) _
  | .div a b, h => by
      simp only [nondecreasing, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [NExpr.eval, eval_update_of_not_mentions env aenv v _ b h.2]
      exact Nat.div_le_div_right (nondecreasing_sound env aenv v hn a h.1)
  | .pow a b, h => by
      simp only [nondecreasing, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with h | h
      · simp only [NExpr.eval, eval_update_of_not_mentions env aenv v _ b h.1]
        exact Nat.pow_le_pow_left (nondecreasing_sound env aenv v hn a h.2) _
      · cases a with
        | lit k =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            simp only [NExpr.eval]
            exact Nat.pow_le_pow_right h.1 (nondecreasing_sound env aenv v hn b h.2)
        | _ => simp at h
  | .tableMax _ b, h => by
      simp only [nondecreasing] at h
      exact tableMaximum_mono _ (nondecreasing_sound env aenv v hn b h)
  | .mod a b, h | .idx _ a, h | .ifLt _ _ a b, h | .recBand _ a b, h => by
      simp only [nondecreasing, Bool.not_eq_true'] at h
      rw [eval_update_of_not_mentions env aenv v n _ h,
        eval_update_of_not_mentions env aenv v n' _ h]

/-- The trip-fit rule: under `v < hi`, an accepted end is at most its value at the last trip. -/
theorem end_le_last (env : Env) (aenv : ArrEnv) (v : String) (e : NExpr)
    (h : nondecreasing v e = true) {k hi : ℕ} (hk : k < hi) :
    e.eval (Env.update env v k) aenv ≤ e.eval (Env.update env v (hi - 1)) aenv :=
  nondecreasing_sound env aenv v (by omega) e h

/-- The template rule: the end is a template `t` at the index's subterm `J`, the step the same
template at `K`, the template never decreases in its argument `x`, and `J ≤ K`; then the end is
at most the step.  (The two evaluation equalities are what the OCaml's structural replacement of
`J` by `x`, and its match of the step against `t`, establish.) -/
theorem template_le (env : Env) (aenv : ArrEnv) (x : String) (t e step : NExpr) (j k : ℕ)
    (ht : nondecreasing x t = true)
    (he : e.eval env aenv = t.eval (Env.update env x j) aenv)
    (hs : step.eval env aenv = t.eval (Env.update env x k) aenv) (hjk : j ≤ k) :
    e.eval env aenv ≤ step.eval env aenv := by
  rw [he, hs]; exact nondecreasing_sound env aenv x hjk t ht

/-- `0 / x` and `0 % x` are zero for every natural `x` (the OCaml `zero_quotients`). -/
theorem zero_quotients (x : ℕ) : 0 / x = 0 ∧ 0 % x = 0 := ⟨Nat.zero_div x, Nat.zero_mod x⟩

end FormalRV.Compile.SysPasses.Monotone
