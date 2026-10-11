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
* a quotient `x / d` by any divisor: `x / d ≤ x`, `d (x / d) ≤ x`, `x / d₁ ≤ x / d₂` when `d₁ ≥ d₂ ≥ 1`, and
  monotone in `x`;
* a power of two: `2^e ≥ 1`, `2^e ≥ e + 1`, `2^e₂ ≥ 2^e₁` when `e₂ ≥ e₁`, twice it when
  `e₂ ≥ e₁ + 1`;
* a prefix maximum: `tablemax(t, b) ≥ t[j]` when `j + 1 ≤ b`, and monotone in `b`;
* a bounded sum: monotone in its bound and its terms (`Monotone.sumBelow_mono`), and additive
  over a split body;
* a product of a fact and an atom is a fact (atoms are naturals);
* a product of two facts is a fact (`ge0`'s products of two linear facts), in particular a fact
  times `2^e - 1` (`Sysc_prove.pow_products`, set by the round-block check).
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

/-- A quotient by any divisor (`Sysc_prove.order_facts`, such as `n / 2^s`) is at most its
numerator, and antitone in the divisor. -/
theorem quot_le_self (x d : ℕ) : x / d ≤ x := Nat.div_le_self x d

theorem quot_mul_le (x d : ℕ) : d * (x / d) ≤ x := by
  rw [Nat.mul_comm]; exact Nat.div_mul_le_self x d

theorem quot_anti (x d₁ d₂ : ℕ) (h : d₂ ≤ d₁) (h0 : 1 ≤ d₂) : x / d₁ ≤ x / d₂ :=
  Nat.div_le_div_left h (by omega)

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

/-! ### Dyadic quotients and telescoping steps (`dyadic-clocks`, `Sysc_schedule.dyadic_facts`) -/

/-- A doubled numerator over a doubled power. -/
theorem dyadic_double (A e : ℕ) : (2 * A) / 2 ^ (e + 1) = A / 2 ^ e := by
  rw [pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_div_mul_left _ _ (by norm_num)]

/-- Twice a floor is at most the floor of the double. -/
theorem floor_double (A d : ℕ) : 2 * (A / d) ≤ (2 * A) / d := Nat.mul_div_le_mul_div_assoc 2 A d

/-- A quotient by the next power of two, doubled, is at most the quotient. -/
theorem dyadic_half (A e : ℕ) : 2 * (A / 2 ^ (e + 1)) ≤ A / 2 ^ e := by
  calc 2 * (A / 2 ^ (e + 1)) ≤ (2 * A) / 2 ^ (e + 1) := floor_double _ _
    _ = A / 2 ^ e := dyadic_double A e

/-- The upper half of a dyadic quotient and its lower half, the next quotient, make it. -/
theorem dyadic_halves (A e : ℕ) : (A / 2 ^ e + 1) / 2 + A / 2 ^ (e + 1) = A / 2 ^ e := by
  have h : A / 2 ^ (e + 1) = A / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  omega

/-- A sum reads its body below its bound only. -/
theorem sumBelow_congr (f g : ℕ → ℕ) : (n : ℕ) → (∀ k < n, f k = g k) → sumBelow f n = sumBelow g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumBelow, sumBelow_congr f g n (fun k hk => h k (by omega)), h n (by omega)]

/-- A step `P k - P (k + 1)` of a quantity that never increases sums to `P 0 - P n`. -/
theorem telescope_down (P : ℕ → ℕ) (hP : ∀ k, P (k + 1) ≤ P k) :
    (n : ℕ) → sumBelow (fun k => P k - P (k + 1)) n = P 0 - P n ∧ P n ≤ P 0
  | 0 => by simp [sumBelow]
  | n + 1 => by
      have ih := telescope_down P hP n
      have := hP n
      simp only [sumBelow, ih.1]
      omega

/-- A step `G (k + 1) - G k` of a quantity that never decreases sums to `G n - G 0`. -/
theorem telescope_up (G : ℕ → ℕ) (hG : ∀ k, G k ≤ G (k + 1)) :
    (n : ℕ) → sumBelow (fun k => G (k + 1) - G k) n = G n - G 0 ∧ G 0 ≤ G n
  | 0 => by simp [sumBelow]
  | n + 1 => by
      have ih := telescope_up G hG n
      have := hG n
      simp only [sumBelow, ih.1]
      omega

/-- The shifted form: `F k = G (k + 1)` only where a trip follows (`k + 2 ≤ n`), `G` never
decreasing and `G ≤ F` on the range.  The steps `F k - G k` sum to at most `F (n - 1) - G 0`. -/
theorem telescope_shift (F G : ℕ → ℕ) (hG : ∀ k, G k ≤ G (k + 1)) (n : ℕ)
    (hFG : ∀ k, k + 2 ≤ n → F k = G (k + 1)) (hge : ∀ k, k + 1 ≤ n → G k ≤ F k) :
    sumBelow (fun k => F k - G k) n ≤ F (n - 1) - G 0 := by
  cases n with
  | zero => simp [sumBelow]
  | succ m =>
      have hc : sumBelow (fun k => F k - G k) m = sumBelow (fun k => G (k + 1) - G k) m :=
        sumBelow_congr _ _ m (fun k hk => by rw [hFG k (by omega)])
      have ht := telescope_up G hG m
      have := hge m (by omega)
      simp only [sumBelow, hc, ht.1, Nat.add_sub_cancel]
      omega

/-- A fact times a natural is a fact. -/
theorem fact_mul (f : ℤ) (a : ℕ) (h : 0 ≤ f) : 0 ≤ (a : ℤ) * f := mul_nonneg (by positivity) h

/-- A product of two facts is a fact. -/
theorem fact_mul_fact (f g : ℤ) (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f * g := mul_nonneg hf hg

/-- `2 ^ e - 1` is a fact, so a fact times it is one (`Sysc_prove.pow_products`). -/
theorem fact_mul_pow_pred (f : ℤ) (e : ℕ) (h : 0 ≤ f) : 0 ≤ ((2 : ℤ) ^ e - 1) * f :=
  fact_mul_fact _ _ (sub_nonneg.mpr (by exact_mod_cast pow_pos' e)) h

end FormalRV.Compile.SysPasses.ProverFacts
