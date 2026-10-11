/-
  FormalRV.Shor.Program.Gidney2025ResidueCRT: the Chinese remainder reconstruction behind the
  residue arithmetic of `Gidney2025Residue` (Gidney 2025, main.tex l.262-288: `r_j = X mod p_j`,
  `u_j = (L/p_j) * inv(L/p_j)`, `V = (Σ r_j u_j) mod L`).

  `powMod_eq_pow_mod` gives `powMod` its specification (`b ^ e % m`, for exponents below the
  fuel's `2 ^ 128`), and `contribOf_eq` that of `contribOf`.  `crt_sum_modEq` is the
  reconstruction for abstract coefficients; `crt_sum_modEq_of_units` shows that for coefficients
  of the shape `(L / p i) * v i` the single law "`1` modulo its own modulus" is enough (it makes
  the moduli pairwise coprime, `coprime_of_units`); `crt_sum_coeff` and `crt_sum_contribOf` are
  the statement for distinct primes, with the inverse by Fermat (`coeff_unit_of_distinct_primes`).
-/
import Mathlib.Tactic
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.Program.Gidney2025Residue

open Finset

/-! ## `powMod` computes the modular power -/

theorem powModAux_eq (m : ℕ) : ∀ (fuel b e acc : ℕ), e < 2 ^ fuel → acc < m →
    powModAux fuel b e m acc = acc * b ^ e % m
  | 0, b, e, acc, he, hacc => by
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, acc, he, hacc => by
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · have hm : 0 < m := by omega
      have he2 : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hsq : acc * b ^ e % m = acc * b ^ (e % 2) * (b * b % m) ^ (e / 2) % m := by
        conv_lhs => rw [← Nat.mod_add_div e 2, pow_add, pow_mul, ← mul_assoc]
        rw [Nat.mul_mod, Nat.pow_mod (b ^ 2), ← Nat.mul_mod, pow_two]
      rw [if_neg (by simpa using h0)]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [if_neg (by simp [h]), powModAux_eq m fuel _ _ _ he2 hacc, hsq, h, pow_zero, mul_one]
      · rw [if_pos (by simp [h]), powModAux_eq m fuel _ _ _ he2 (Nat.mod_lt _ hm), hsq, h,
          pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- `powMod b e m` is `b ^ e % m` at a modulus above `1`, for exponents below `2 ^ 128` (the
fuel of the repeated squaring). -/
theorem powMod_eq_pow_mod (b e m : ℕ) (hm : 1 < m) (he : e < 2 ^ 128) :
    powMod b e m = b ^ e % m := by
  rw [powMod, if_neg (by omega), powModAux_eq m 128 _ _ _ he hm, one_mul, ← Nat.pow_mod]

/-- `contribOf L p` is `(L / p) * ((L / p) ^ (p - 2) % p)` for a modulus `1 < p < 2 ^ 128`. -/
theorem contribOf_eq (L p : ℕ) (hp : 1 < p) (hsmall : p < 2 ^ 128) :
    contribOf L p = L / p * ((L / p) ^ (p - 2) % p) := by
  rw [contribOf, modInv, powMod_eq_pow_mod _ _ _ hp (by omega)]

/-! ## The Chinese remainder reconstruction -/

/-- Congruent modulo each of pairwise coprime moduli, congruent modulo their product. -/
theorem modEq_prod_range {p : ℕ → ℕ} {n a b : ℕ}
    (hco : ∀ i < n, ∀ k < n, i ≠ k → Nat.Coprime (p i) (p k))
    (h : ∀ i < n, a ≡ b [MOD p i]) : a ≡ b [MOD ∏ i ∈ range n, p i] := by
  induction n with
  | zero => simpa using Nat.modEq_one
  | succ n ih =>
    rw [prod_range_succ]
    refine (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      ⟨ih (fun i hi k hk => hco i (by omega) k (by omega)) (fun i hi => h i (by omega)),
        h n (Nat.lt_succ_self n)⟩
    exact Nat.Coprime.prod_left fun i hi =>
      hco i (by have := mem_range.mp hi; omega) n (Nat.lt_succ_self n)
        (by have := mem_range.mp hi; omega)

/-- ★ **Reconstruction from residues.** Coefficients `u i` that are `1` modulo their own modulus
and `0` modulo every other one rebuild any `X` modulo the product of pairwise coprime moduli. -/
theorem crt_sum_modEq (p u : ℕ → ℕ) (n : ℕ)
    (hco : ∀ i < n, ∀ k < n, i ≠ k → Nat.Coprime (p i) (p k))
    (hunit : ∀ i < n, u i ≡ 1 [MOD p i])
    (hdvd : ∀ i < n, ∀ k < n, i ≠ k → p k ∣ u i) (X : ℕ) :
    ∑ i ∈ range n, X % p i * u i ≡ X [MOD ∏ i ∈ range n, p i] := by
  refine modEq_prod_range hco fun k hk => ?_
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum,
    sum_eq_single_of_mem k (mem_range.mpr hk) fun i hi hik => by
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff (u i) (p k)).mpr
        (hdvd i (mem_range.mp hi) k hk hik), mul_zero],
    Nat.cast_mul, ZMod.natCast_mod, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hunit k hk),
    Nat.cast_one, mul_one]

/-- With coefficients `(L / p i) * v i` that are `1` modulo their own modulus, every other modulus
divides the cofactor `L / p i`. -/
private theorem units_dvd_quot {p v : ℕ → ℕ} {n : ℕ}
    (hunit : ∀ i < n, (∏ k ∈ range n, p k) / p i * v i ≡ 1 [MOD p i]) :
    ∀ i < n, ∀ k < n, i ≠ k → p k ∣ (∏ j ∈ range n, p j) / p i := by
  intro i hi k hk hik
  have hpos : 0 < p i := by
    rcases Nat.eq_zero_or_pos (p i) with h0 | h0
    · have h := hunit i hi
      rw [h0, Nat.div_zero, zero_mul] at h
      exact absurd (Nat.modEq_zero_iff.mp h) (by decide)
    · exact h0
  rw [← mul_prod_erase (range n) p (mem_range.mpr hi), Nat.mul_div_cancel_left _ hpos]
  exact dvd_prod_of_mem p (mem_erase.mpr ⟨Ne.symm hik, mem_range.mpr hk⟩)

/-- ★ Coefficients `(L / p i) * v i`, `L` the product of the moduli, that are `1` modulo their own
modulus force the moduli to be pairwise coprime. -/
theorem coprime_of_units (p v : ℕ → ℕ) (n : ℕ)
    (hunit : ∀ i < n, (∏ k ∈ range n, p k) / p i * v i ≡ 1 [MOD p i]) :
    ∀ i < n, ∀ k < n, i ≠ k → Nat.Coprime (p i) (p k) := by
  intro i hi k hk hik
  have h1 : Nat.gcd ((∏ j ∈ range n, p j) / p k * v k) (p k) = 1 := by
    rw [(hunit k hk).gcd_eq]; exact Nat.gcd_one_left _
  exact Nat.Coprime.coprime_dvd_left (units_dvd_quot hunit k hk i hi (Ne.symm hik))
    (Nat.Coprime.coprime_mul_right h1)

/-- ★ The reconstruction for the coefficients `u i = (L / p i) * v i`: it is enough that each is
`1` modulo its own modulus. -/
theorem crt_sum_modEq_of_units (p v : ℕ → ℕ) (n : ℕ)
    (hunit : ∀ i < n, (∏ k ∈ range n, p k) / p i * v i ≡ 1 [MOD p i]) (X : ℕ) :
    ∑ i ∈ range n, X % p i * ((∏ k ∈ range n, p k) / p i * v i) ≡
      X [MOD ∏ k ∈ range n, p k] :=
  crt_sum_modEq p (fun i => (∏ k ∈ range n, p k) / p i * v i) n (coprime_of_units p v n hunit)
    hunit (fun i hi k hk hik => Dvd.dvd.mul_right (units_dvd_quot hunit i hi k hk hik) _) X

/-- Fermat's inverse: `a * a ^ (p - 2)` is `1` modulo a prime `p` not dividing `a`. -/
theorem mul_pow_sub_two_modEq_one {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    a * (a ^ (p - 2) % p) ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha).symm
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp, show p - 1 = (p - 2) + 1 by have := hp.two_le; omega,
    pow_succ'] at h
  exact ((Nat.mod_modEq _ _).mul_left a).trans h

/-- The coefficient of a family of distinct primes is `1` modulo its own prime: a prime does not
divide the product of the others, and Fermat inverts that product. -/
theorem coeff_unit_of_distinct_primes (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, (p i).Prime)
    (hinj : ∀ i < n, ∀ k < n, p i = p k → i = k) (i : ℕ) (hi : i < n) :
    (∏ k ∈ range n, p k) / p i * (((∏ k ∈ range n, p k) / p i) ^ (p i - 2) % p i) ≡
      1 [MOD p i] := by
  refine mul_pow_sub_two_modEq_one (hp i hi) ?_
  rw [← mul_prod_erase (range n) p (mem_range.mpr hi),
    Nat.mul_div_cancel_left _ (hp i hi).pos, (hp i hi).prime.dvd_finset_prod_iff]
  rintro ⟨k, hk, hd⟩
  have hk' := mem_erase.mp hk
  exact hk'.1 (hinj k (mem_range.mp hk'.2) i hi
    ((Nat.prime_dvd_prime_iff_eq (hp i hi) (hp k (mem_range.mp hk'.2))).mp hd).symm)

/-- ★★ **T2, the residue system of distinct primes.** With `L = ∏ p i` over distinct primes and
the coefficient `(L / p i) * ((L / p i) ^ (p i - 2) % p i)` (the program's `contribOf(L, p i)`),
`Σ_i (X mod p_i) · u_i ≡ X (mod L)`. -/
theorem crt_sum_coeff (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, (p i).Prime)
    (hinj : ∀ i < n, ∀ k < n, p i = p k → i = k) (X : ℕ) :
    ∑ i ∈ range n, X % p i *
        ((∏ k ∈ range n, p k) / p i * (((∏ k ∈ range n, p k) / p i) ^ (p i - 2) % p i)) ≡
      X [MOD ∏ k ∈ range n, p k] :=
  crt_sum_modEq_of_units p _ n (coeff_unit_of_distinct_primes p n hp hinj) X

/-- ★★ **T2 for `contribOf`**, at primes below `2 ^ 128` (the range of `powMod`'s fuel). -/
theorem crt_sum_contribOf (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, (p i).Prime)
    (hinj : ∀ i < n, ∀ k < n, p i = p k → i = k) (hsmall : ∀ i < n, p i < 2 ^ 128) (X : ℕ) :
    ∑ i ∈ range n, X % p i * contribOf (∏ k ∈ range n, p k) (p i) ≡
      X [MOD ∏ k ∈ range n, p k] := by
  have h := crt_sum_coeff p n hp hinj X
  rwa [sum_congr rfl fun i hi => by
    rw [contribOf_eq _ _ (hp i (mem_range.mp hi)).one_lt (hsmall i (mem_range.mp hi))]]

#verify_clean powMod_eq_pow_mod
#verify_clean contribOf_eq
#verify_clean crt_sum_modEq
#verify_clean coprime_of_units
#verify_clean crt_sum_modEq_of_units
#verify_clean coeff_unit_of_distinct_primes
#verify_clean crt_sum_coeff
#verify_clean crt_sum_contribOf

end FormalRV.Shor.Program.Gidney2025Residue
