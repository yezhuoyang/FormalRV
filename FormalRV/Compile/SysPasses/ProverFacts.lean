import FormalRV.Compile.SysPasses.Monotone

/-!
# The facts the staged prover assumes about its atoms (checker certificates, layer 2)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §7.  OCaml: `Sysc_prove` (`split`, `ge0`: base and
strong facts), `Sysc_lin` (`lemmas`: floor quotients).

The prover turns an inequality between index expressions into one between polynomials over
natural-valued atoms, and adds facts about those atoms.  `Certificate.checkTree_sound` re-checks
the arithmetic given the facts; this module proves the facts themselves, for the value each atom
denotes under `NExpr.eval` (a truncated subtraction, a floor quotient, a power, a prefix maximum,
a bounded sum):

* a subtraction `k = a -. b` splits into `a ≥ b + 1 ∧ k = a - b` or `b ≥ a ∧ k = 0`, and `k ≤ a`;
* a floor quotient `q = n / g` with `g ≥ 1`: `g q ≤ n ≤ g q + g - 1`, `q ≥ 1` when `n ≥ g`, and
  `q₂ - q₁ ≥ 1` when `n₂ - n₁ ≥ g`;
* a power of two: `2^e ≥ 1`, `2^e ≥ e + 1`, `2^e₂ ≥ 2^e₁` when `e₂ ≥ e₁`, twice it when
  `e₂ ≥ e₁ + 1`;
* a prefix maximum: `tablemax(t, b) ≥ t[j]` when `j + 1 ≤ b`, and monotone in `b`;
* a bounded sum: monotone in its bound and its terms (`Monotone.sumBelow_mono`), and additive
  over a split body;
* a product of a fact and an atom is a fact (atoms are naturals).
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.ProverFacts

open FormalRV.Symbolic

/-- The two cases of a truncated subtraction, each with its value. -/
theorem monus_cases (a b : ℕ) : (b + 1 ≤ a ∧ ((a - b : ℕ) : ℤ) = (a : ℤ) - b) ∨ (a ≤ b ∧ a - b = 0) := by
  rcases Nat.lt_or_ge b a with h | h
  · left; exact ⟨h, Nat.cast_sub h.le⟩
  · right; exact ⟨h, Nat.sub_eq_zero_of_le h⟩

theorem monus_le (a b : ℕ) : a - b ≤ a := Nat.sub_le a b

/-- A presence `1 -. (1 -. y)` is at most one, and one exactly when `y ≥ 1`. -/
theorem presence (y : ℕ) : 1 - (1 - y) ≤ 1 ∧ (1 - (1 - y) = 1 ↔ 1 ≤ y) := by omega

/-- The floor's definition. -/
theorem floor_bounds (n g : ℕ) (hg : 1 ≤ g) : g * (n / g) ≤ n ∧ n ≤ g * (n / g) + g - 1 := by
  refine ⟨Nat.mul_div_le n g, ?_⟩
  have := Nat.div_add_mod n g
  have := Nat.mod_lt n (by omega : 0 < g)
  omega

theorem floor_pos (n g : ℕ) (hg : 1 ≤ g) (h : g ≤ n) : 1 ≤ n / g :=
  (Nat.one_le_div_iff (by omega)).mpr h

theorem floor_step (n₁ n₂ g : ℕ) (hg : 1 ≤ g) (h : n₁ + g ≤ n₂) : n₁ / g + 1 ≤ n₂ / g := by
  have : (n₁ + g) / g = n₁ / g + 1 := by rw [Nat.add_div_right _ (by omega)]
  rw [← this]; exact Nat.div_le_div_right h

theorem floor_mono (n₁ n₂ g : ℕ) (h : n₁ ≤ n₂) : n₁ / g ≤ n₂ / g := Nat.div_le_div_right h

theorem pow_pos' (e : ℕ) : 1 ≤ 2 ^ e := Nat.one_le_two_pow

theorem pow_ge_succ (e : ℕ) : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self

theorem pow_mono (e₁ e₂ : ℕ) (h : e₁ ≤ e₂) : 2 ^ e₁ ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by norm_num) h

theorem pow_double (e₁ e₂ : ℕ) (h : e₁ + 1 ≤ e₂) : 2 * 2 ^ e₁ ≤ 2 ^ e₂ := by
  have := pow_mono (e₁ + 1) e₂ h; rw [pow_succ] at this; omega

/-- An entry below the bound is at most the prefix maximum. -/
theorem entry_le_tableMaximum (t : ℕ → ℕ) : (b j : ℕ) → j + 1 ≤ b → t j ≤ tableMaximum t b
  | 0, _, h => by omega
  | b + 1, j, h => by
      simp only [tableMaximum]
      rcases Nat.lt_or_ge j b with hj | hj
      · exact le_trans (entry_le_tableMaximum t b j hj) (le_max_left _ _)
      · have : j = b := by omega
        subst this; exact le_max_right _ _

theorem tableMaximum_mono (t : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : tableMaximum t a ≤ tableMaximum t b :=
  Monotone.tableMaximum_mono t h

/-- A sum of a split body is the sum of the parts. -/
theorem sumBelow_add (f g : ℕ → ℕ) : (n : ℕ) → sumBelow (fun k => f k + g k) n = sumBelow f n + sumBelow g n
  | 0 => rfl
  | n + 1 => by simp only [sumBelow, sumBelow_add f g n]; ring

theorem sumBelow_mono (f g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (hfg : ∀ k < a, f k ≤ g k) :
    sumBelow f a ≤ sumBelow g b := Monotone.sumBelow_mono f g hab hfg

/-- A count of present terms: `Σ k < N . [x - (k + c) ≥ 1]` is `min N (x - c)`. -/
theorem presence_count (x c : ℕ) : (N : ℕ) → sumBelow (fun k => 1 - (1 - (x - (k + c)))) N = min N (x - c)
  | 0 => by simp [sumBelow]
  | N + 1 => by
      simp only [sumBelow, presence_count x c N]
      omega

/-- A fact times a natural is a fact. -/
theorem fact_mul (f : ℤ) (a : ℕ) (h : 0 ≤ f) : 0 ≤ (a : ℤ) * f := mul_nonneg (by positivity) h

end FormalRV.Compile.SysPasses.ProverFacts
