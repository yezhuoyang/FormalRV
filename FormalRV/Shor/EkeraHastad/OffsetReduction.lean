import FormalRV.Shor.EkeraHastad.ModularLabels

/-!
# Ekerå's offset reduction for RSA integers

Ekerå (ePrint 2017/1122, App. A.2) factors an RSA integer `N = pq`, `p` and `q` odd primes of `l`
bits, through the short discrete logarithm of `x = g^{f(N)}`, `f(N) = (N − 1)/2 − 2^{l−1}`:
`f(N) = d + (p − 1)(q − 1)/2` with `d = (p − 1)/2 + (q − 1)/2 − 2^{l−1}`, and every `g` coprime to `N`
has `g^{(p−1)(q−1)/2} ≡ 1` (the exponent is a multiple of both `p − 1` and `q − 1`), so
`g^{f(N)} ≡ g^d` (`pow_semiprime_offset_modEq`). `d < 2^{l−1}` is short, and
`p + q = 2(d + 2^{l−1} + 1)` recovers the factors.

This replaces the simplified `g^{N+1} ≡ g^{p+q}` (`FactoringReduction.pow_semiprime_add_one_modEq`),
whose `d = p + q` exceeds `2^m` at the costed `m = l − 1`.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.OffsetReduction

/-- For odd distinct primes, `g^{(p−1)(q−1)/2} ≡ 1 (mod pq)` whenever `g` is coprime to `pq`. -/
theorem pow_half_totient_modEq_one (g p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) :
    Nat.ModEq (p * q) (g ^ ((p - 1) * (q - 1) / 2)) 1 := by
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hgp : g.Coprime p := Nat.Coprime.coprime_mul_right_right hg
  have hgq : g.Coprime q := Nat.Coprime.coprime_mul_left_right hg
  have hfp : Nat.ModEq p (g ^ (p - 1)) 1 := by
    have h := Nat.ModEq.pow_totient hgp
    rwa [Nat.totient_prime hp] at h
  have hfq : Nat.ModEq q (g ^ (q - 1)) 1 := by
    have h := Nat.ModEq.pow_totient hgq
    rwa [Nat.totient_prime hq] at h
  have e1 : (p - 1) * (q - 1) / 2 = (p - 1) * ((q - 1) / 2) := by
    rw [Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero (by omega))]
  have e2 : (p - 1) * (q - 1) / 2 = (q - 1) * ((p - 1) / 2) := by
    rw [Nat.mul_comm (p - 1), Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero (by omega))]
  have h1 : Nat.ModEq p (g ^ ((p - 1) * (q - 1) / 2)) 1 := by
    rw [e1, pow_mul]
    simpa using hfp.pow ((q - 1) / 2)
  have h2 : Nat.ModEq q (g ^ ((p - 1) * (q - 1) / 2)) 1 := by
    rw [e2, pow_mul]
    simpa using hfq.pow ((p - 1) / 2)
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp ⟨h1, h2⟩

/-- ★★ **Ekerå's offset base**: `g^{(pq−1)/2 − s} ≡ g^{(p−1)/2 + (q−1)/2 − s} (mod pq)` for odd
distinct primes and any offset `s ≤ (p − 1)/2 + (q − 1)/2`. -/
theorem pow_semiprime_offset_modEq (g p q s : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hs : s ≤ (p - 1) / 2 + (q - 1) / 2) :
    Nat.ModEq (p * q) (g ^ ((p * q - 1) / 2 - s)) (g ^ ((p - 1) / 2 + (q - 1) / 2 - s)) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b + 1 := ⟨q / 2, by omega⟩
  have hsplit : ((2 * a + 1) * (2 * b + 1) - 1) / 2 - s =
      ((2 * a + 1 - 1) / 2 + (2 * b + 1 - 1) / 2 - s) +
        (2 * a + 1 - 1) * (2 * b + 1 - 1) / 2 := by
    have h1 : (2 * a + 1 - 1) / 2 = a := by omega
    have h2 : (2 * b + 1 - 1) / 2 = b := by omega
    have h3 : (2 * a + 1 - 1) * (2 * b + 1 - 1) / 2 = 2 * (a * b) := by
      rw [show 2 * a + 1 - 1 = 2 * a by omega, show 2 * b + 1 - 1 = 2 * b by omega,
        show 2 * a * (2 * b) = 2 * (2 * (a * b)) by ring, Nat.mul_div_cancel_left _ two_pos]
    have h4 : ((2 * a + 1) * (2 * b + 1) - 1) / 2 = 2 * (a * b) + a + b := by
      rw [show (2 * a + 1) * (2 * b + 1) - 1 = 2 * (2 * (a * b) + a + b) by ring_nf; omega,
        Nat.mul_div_cancel_left _ two_pos]
    rw [h1, h2] at hs
    rw [h1, h2, h3, h4]
    omega
  rw [hsplit, pow_add]
  have hone := pow_half_totient_modEq_one g (2 * a + 1) (2 * b + 1) hp hq hpq hp2 hq2 hg
  simpa using (Nat.ModEq.refl (g ^ ((2 * a + 1 - 1) / 2 + (2 * b + 1 - 1) / 2 - s))).mul hone

/-- The offset base as a modular unit. -/
theorem public_offset_power_eq (g p q s : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hs : s ≤ (p - 1) / 2 + (q - 1) / 2) :
    ZMod.unitOfCoprime g hg ^ ((p * q - 1) / 2 - s) =
      ZMod.unitOfCoprime g hg ^ ((p - 1) / 2 + (q - 1) / 2 - s) := by
  apply Units.ext
  have h := (ZMod.natCast_eq_natCast_iff' (g ^ ((p * q - 1) / 2 - s))
    (g ^ ((p - 1) / 2 + (q - 1) / 2 - s)) (p * q)).mpr
    (pow_semiprime_offset_modEq g p q s hp hq hpq hp2 hq2 hg hs)
  simpa using h

/-- ★★ **The inverse offset base gives the signed exponent `A − dB`**, `d` the short logarithm. -/
theorem public_offset_product_eq_integer_power (g p q s A B : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hs : s ≤ (p - 1) / 2 + (q - 1) / 2) :
    ZMod.unitOfCoprime g hg ^ A * (ZMod.unitOfCoprime g hg ^ ((p * q - 1) / 2 - s))⁻¹ ^ B =
      ZMod.unitOfCoprime g hg ^
        ((A : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - s : Nat) : ℤ) * B) := by
  rw [public_offset_power_eq g p q s hp hq hpq hp2 hq2 hg hs, inv_pow, ← pow_mul]
  rw [show (((p - 1) / 2 + (q - 1) / 2 - s : Nat) : ℤ) * B =
      ((((p - 1) / 2 + (q - 1) / 2 - s) * B : Nat) : ℤ) by push_cast; rfl]
  rw [zpow_natCast_sub_natCast, div_eq_mul_inv]

/-- The factor sum from the short logarithm: `p + q = 2(d + s + 1)`. -/
theorem factor_sum_of_offset (p q s d : Nat) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hd : d = (p - 1) / 2 + (q - 1) / 2 - s)
    (hs : s ≤ (p - 1) / 2 + (q - 1) / 2) :
    p + q = 2 * (d + s + 1) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have := hp.two_le
  have := hq.two_le
  omega

/-- The converse read of the factor sum: from `p + q = 2(d + 2^m + 1)` and an odd `N = pq`, both
primes are odd, `d` is the short logarithm `(p − 1)/2 + (q − 1)/2 − 2^m`, and the offset `2^m` is
below both `(p − 1)/2 + (q − 1)/2` and `(N − 1)/2`. -/
theorem offset_of_factor_sum (p q d m N : Nat) (hp : p.Prime) (hq : q.Prime) (hNpq : N = p * q)
    (hodd : N % 2 = 1) (hsum : 2 * (d + 2 ^ m + 1) = p + q) :
    p ≠ 2 ∧ q ≠ 2 ∧ d = (p - 1) / 2 + (q - 1) / 2 - 2 ^ m ∧
      2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2 ∧ 2 ^ m ≤ (N - 1) / 2 := by
  have hp2 : p ≠ 2 := by
    rintro rfl; rw [hNpq, Nat.mul_mod_right] at hodd; omega
  have hq2 : q ≠ 2 := by
    rintro rfl; rw [hNpq, Nat.mul_mod_left] at hodd; omega
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine ⟨hp2, hq2, by omega, by omega, ?_⟩
  have hprod : 3 * (p + q) ≤ p * q + 9 := by nlinarith
  rw [hNpq]
  omega

#verify_clean pow_half_totient_modEq_one
#verify_clean pow_semiprime_offset_modEq
#verify_clean public_offset_power_eq
#verify_clean public_offset_product_eq_integer_power
#verify_clean factor_sum_of_offset
#verify_clean offset_of_factor_sum

end FormalRV.Shor.EkeraHastad.OffsetReduction