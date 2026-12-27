import Mathlib.NumberTheory.LucasPrimality
import Mathlib.GroupTheory.OrderOfElement

/-!
# Scalable certificates for the number-theoretic clauses of a Shor `requires` block

This module gives certificates that check the number-theoretic clauses of a Shor `requires` block at
cryptographic size without enumeration. `pmAux` is square-and-multiply modular power, correct for
any exponent below `2^fuel` (`pmAux_spec`, `pmAux_eq`), so the kernel evaluates a 2048-bit power in
a few thousand steps. `smallPrime` checks small primes by bounded trial division
(`smallPrime_prime`), and a Lucas certificate `lucasOK` gives `Nat.Prime p` and
`orderOf (a : ZMod p) = p - 1` from the prime factors of `p - 1` (`lucasOK_spec`).
`period_guard_of_primitive_roots` turns primitive roots modulo `p` and `q` into the period guard
`∀ t < lcm (p-1) (q-1), t = 0 ∨ g^t % (p*q) ≠ 1`.
-/

namespace FormalRV.Shor.Witness

/-! ## §1. Modular power by squaring -/

/-- `pmAux f b e m acc`: square-and-multiply with at most `f` steps. -/
def pmAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
      if e = 0 then acc
      else pmAux f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

theorem pmAux_spec (m : ℕ) : ∀ (f b e acc : ℕ), e < 2 ^ f →
    pmAux f b e m acc % m = acc * b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [pmAux]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [pmAux]
    · simp only [pmAux, h0, ite_false]
      have he2 : e / 2 < 2 ^ f := by
        rw [pow_succ] at he; omega
      rw [ih _ _ _ he2]
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        conv_lhs => rw [← Nat.div_add_mod e 2]
        rw [pow_add, pow_mul, sq]
      rw [hsplit]
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.pow _ (Nat.mod_modEq _ _)
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, zero_ne_one, ite_false, pow_zero, mul_one]
        exact Nat.ModEq.mul_left acc hsq
      · simp only [h, ite_true, pow_one]
        have := (Nat.mod_modEq (acc * b) m).mul hsq
        calc acc * b % m * (b * b % m) ^ (e / 2) % m
            = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by rw [mul_assoc, mul_comm b]

/-- `b ^ e % m` for `e < 2 ^ f`. -/
theorem pmAux_eq (f b e m : ℕ) (he : e < 2 ^ f) : pmAux f (b % m) e m 1 % m = b ^ e % m := by
  rw [pmAux_spec m f (b % m) e 1 he, one_mul, ← Nat.pow_mod]

/-! ## §2. Small primes by bounded trial division -/

/-- `ℓ` is prime, checked by trial division by `2 .. B + 1` (valid for `ℓ < B * B`). -/
def smallPrime (B ℓ : ℕ) : Bool :=
  decide (2 ≤ ℓ) && decide (ℓ < B * B)
    && (List.range' 2 B).all (fun d => decide (ℓ < d * d) || decide (ℓ % d ≠ 0))

theorem smallPrime_prime {B ℓ : ℕ} (h : smallPrime B ℓ = true) : ℓ.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true] at h
  obtain ⟨⟨h2, hB⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun d hd2 hds hdvd => ?_⟩
  have hdd : d * d ≤ ℓ := Nat.le_sqrt.mp hds
  have hdB : d < B + 2 := by
    by_contra hc
    have : B * B < d * d := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
  rcases hall d ⟨hd2, by omega⟩ with hlt | hne
  · exact absurd hdd (by simpa using hlt)
  · have hne' : ℓ % d ≠ 0 := by simpa using hne
    exact hne' (Nat.mod_eq_zero_of_dvd hdvd)

/-! ## §3. Lucas certificates -/

/-- The certificate check: `p - 1` is the product of `fs`, every element of `fs` is a small prime,
`a ^ (p-1) ≡ 1`, and `a ^ ((p-1)/ℓ) ≢ 1 (mod p)` for every `ℓ ∈ fs`; powers by `pmAux` with
fuel `f`. -/
def lucasOK (f B p a : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2 ^ f) && decide (p - 1 = fs.prod) && fs.all (smallPrime B)
    && decide (pmAux f (a % p) (p - 1) p 1 % p = 1)
    && fs.all (fun ℓ => decide (pmAux f (a % p) ((p - 1) / ℓ) p 1 % p ≠ 1))

theorem natCast_pow_eq_one {p x e : ℕ} (h : x ^ e % p = 1) : ((x : ZMod p) ^ e) = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]

theorem natCast_pow_ne_one {p x e : ℕ} (hp : 1 < p) (h : x ^ e % p ≠ 1) :
    ((x : ZMod p) ^ e) ≠ 1 := by
  intro h1
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp] at h1
  exact h h1

theorem lucasOK_spec {f B p a : ℕ} {fs : List ℕ} (h : lucasOK f B p a fs = true) :
    p.Prime ∧ orderOf (a : ZMod p) = p - 1 := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp1, hpf⟩, hprod⟩, hsmall⟩, hferm⟩, hdiv⟩ := h
  have hfsprime : ∀ ℓ ∈ fs, ℓ.Prime := fun ℓ hℓ => smallPrime_prime (hsmall ℓ hℓ)
  have hcover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ fs := by
    intro q hq hdvd
    rw [hprod] at hdvd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hfsprime x hx)).mp hqx]
  have hlt : p - 1 < 2 ^ f := by omega
  have hferm' : a ^ (p - 1) % p = 1 := by rw [← pmAux_eq f a (p - 1) p hlt]; exact hferm
  have hdiv' : ∀ ℓ ∈ fs, a ^ ((p - 1) / ℓ) % p ≠ 1 := by
    intro ℓ hℓ
    rw [← pmAux_eq f a ((p - 1) / ℓ) p (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    exact hdiv ℓ hℓ
  have ha : ((a : ZMod p) ^ (p - 1)) = 1 := natCast_pow_eq_one hferm'
  have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → ((a : ZMod p) ^ ((p - 1) / q)) ≠ 1 :=
    fun q hq hdvd => natCast_pow_ne_one hp1 (hdiv' q (hcover q hq hdvd))
  exact ⟨lucas_primality p (a : ZMod p) ha hd,
    orderOf_eq_of_pow_and_pow_div_prime (by omega) ha hd⟩

/-! ## §4. The period guard -/

/-- The period guard from primitive roots mod `p` and mod `q`. -/
theorem period_guard_of_primitive_roots {p q g : ℕ}
    (hgp : orderOf (g : ZMod p) = p - 1) (hgq : orderOf (g : ZMod q) = q - 1) :
    ∀ t < Nat.lcm (p - 1) (q - 1), t = 0 ∨ g ^ t % (p * q) ≠ 1 := by
  intro t ht
  by_cases h0 : t = 0
  · exact Or.inl h0
  right
  intro h1
  have hmodp : g ^ t % p = 1 % p := by
    rw [← Nat.mod_mod_of_dvd (g ^ t) (Dvd.intro q rfl), h1]
  have hmodq : g ^ t % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd (g ^ t) (Dvd.intro_left p rfl), h1]
  have hpow : ∀ {r : ℕ}, g ^ t % r = 1 % r → ((g : ZMod r) ^ t) = 1 := by
    intro r h
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact h
  have hdp : p - 1 ∣ t := hgp ▸ orderOf_dvd_of_pow_eq_one (hpow hmodp)
  have hdq : q - 1 ∣ t := hgq ▸ orderOf_dvd_of_pow_eq_one (hpow hmodq)
  have := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hdp hdq)
  omega

end FormalRV.Shor.Witness
