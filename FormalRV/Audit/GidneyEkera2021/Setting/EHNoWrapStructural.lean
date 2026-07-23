/-
  FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural
  ════════════════════════════════════════════════════════════════════════════
  SHARPENING the EHNoWrap order residual into LEGIBLE RSA number theory.

  `ehNoWrap_of_order_lb_ge2021` (EHNoWrapDischarge.lean) reduced `EHNoWrap S` to an opaque lower bound on the
  multiplicative order `2^(2·S.m − 19) ≤ S.r`.  Here we SHARPEN that bound into legible structural conditions on
  the RSA modulus: `S.r = ord_N(g) ≥ 2^(2m−19)` follows from

    (maximal order)  `S.r = lcm(p−1, q−1)` = λ(N)      [g has maximal order — holds WHP, ASSUMED]
    (balanced primes) `2^a ≤ p−1`, `2^b ≤ q−1`          [p, q are ~m-bit, ASSUMED]
    (small shared factor) `gcd(p−1, q−1) ≤ 2^c`          [ASSUMED — holds WHP]
    (fits)            `c + (2m−19) ≤ a + b`              [pure arithmetic side-condition]

  via `λ(N) = lcm(p−1,q−1) = (p−1)(q−1)/gcd(p−1,q−1) ≥ 2^(a+b)/2^c ≥ 2^(2m−19)`.  The core arithmetic
  (`Nat.gcd_mul_lcm`) is PROVEN with NO new assumption; only `ord(g)=λ(N)`, the balance, and the small-gcd are
  honestly-labeled hypotheses (each holds for random RSA but is assumed, not proven WHP here).

  ⚠️ WHY NOT THE PROBABILISTIC VERSION (A): STEP-0 Mathlib inventory.  Proving `ord(g) ≥ 2^(2m−19)` for a
  RANDOM `g` (rather than assuming maximal order) needs a bound on the FRACTION of small-order elements of
  `(ZMod N)ˣ`.  Mathlib has small-order counts only for CYCLIC groups (`IsCyclic.card_orderOf_eq_totient`),
  NOT for the non-cyclic `(ZMod pq)ˣ ≃ (ZMod p)ˣ × (ZMod q)ˣ`, and NO divisor-sum density estimate
  (`∑_{d<B} φ(d)` bound).  So the WHP discharge is a genuine gap requiring absent analytic number theory; the
  structural reduction below is the honest sharpening — it replaces the opaque order bound with legible
  conditions (maximal order, balanced primes, small `gcd(p−1,q−1)`), each standard for random RSA.
-/
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapDischarge
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

namespace FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge (ehNoWrap_of_order_lb_ge2021)

/-- **★ `K ≤ lcm a b` from `gcd a b · K ≤ a · b`** (avoiding `Nat` division).  Since
    `gcd a b · lcm a b = a · b` (`Nat.gcd_mul_lcm`), `gcd a b · K ≤ a · b = gcd a b · lcm a b`, and cancelling
    `gcd a b > 0` gives `K ≤ lcm a b`.  This is `λ(N) = lcm(p−1,q−1) ≥ 2^(2m−19)` in disguise. -/
theorem le_lcm_of_gcd_mul_le {a b K : ℕ} (ha : 0 < a) (h : Nat.gcd a b * K ≤ a * b) :
    K ≤ Nat.lcm a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have : Nat.gcd a b * K ≤ Nat.gcd a b * Nat.lcm a b := by rw [Nat.gcd_mul_lcm]; exact h
  exact Nat.le_of_mul_le_mul_left this hg

/-- **★ The balanced-prime + small-gcd bound.**  `gcd(p−1,q−1) · 2^t ≤ (p−1)(q−1)` from `2^a ≤ p−1`,
    `2^b ≤ q−1`, `gcd(p−1,q−1) ≤ 2^c`, and `c + t ≤ a + b` — pure `Nat` power arithmetic. -/
theorem balanced_gcd_bound {p q a b c t : ℕ} (hp : 2 ^ a ≤ p - 1) (hq : 2 ^ b ≤ q - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) ≤ 2 ^ c) (harith : c + t ≤ a + b) :
    Nat.gcd (p - 1) (q - 1) * 2 ^ t ≤ (p - 1) * (q - 1) := by
  calc Nat.gcd (p - 1) (q - 1) * 2 ^ t
      ≤ 2 ^ c * 2 ^ t := by gcongr
    _ = 2 ^ (c + t) := (pow_add 2 c t).symm
    _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) harith
    _ = 2 ^ a * 2 ^ b := pow_add 2 a b
    _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul hp hq

/-- **★★★ EHNoWrap from legible RSA structure.**  `EHNoWrap S` under the GE2021 register convention
    `S.ℓ + 20 ≤ S.m`, given: `g` has MAXIMAL order `S.r = lcm(p−1,q−1) = λ(N)` (WHP, assumed); the primes are
    balanced `2^a ≤ p−1`, `2^b ≤ q−1` (assumed); `gcd(p−1,q−1) ≤ 2^c` is small (WHP, assumed); and the
    arithmetic fit `c + (2·S.m − 19) ≤ a + b`.  Composes into `ehNoWrap_of_order_lb_ge2021`.  This SHARPENS the
    opaque `2^(2m−19) ≤ r` residual into standard RSA conditions — the residual is now
    `{ord(g)=λ(N), balanced primes, small gcd(p−1,q−1)}`, each holding WHP for random RSA but ASSUMED here
    (the WHP proof is the gap, §A above).  The faithful capstone is untouched. -/
theorem ehNoWrap_of_maxorder_balanced (S : EHWeldSetting) {p q a b c : ℕ}
    (hℓm : S.ℓ + 20 ≤ S.m)
    (hord : S.r = Nat.lcm (p - 1) (q - 1)) (hp0 : 0 < p - 1)
    (hp : 2 ^ a ≤ p - 1) (hq : 2 ^ b ≤ q - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) ≤ 2 ^ c) (harith : c + (2 * S.m - 19) ≤ a + b) :
    EHNoWrap S := by
  apply ehNoWrap_of_order_lb_ge2021 S hℓm
  rw [hord]
  exact le_lcm_of_gcd_mul_le hp0 (balanced_gcd_bound hp hq hgcd harith)

/-- **★ The Carmichael function of an odd prime is `p − 1`** (`= φ(p)`, via Mathlib's
    `carmichael_pow_of_prime_ne_two` at `n = 1`). -/
theorem carmichael_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ArithmeticFunction.Carmichael p = p - 1 := by
  have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two (p := p) 1 hp hp2
  rw [pow_one] at h
  rw [h, Nat.totient_prime hp]

/-- **★ `λ(p·q) = lcm(p−1, q−1)` for distinct odd primes** — grounding "maximal order" as the ACTUAL
    Carmichael function `λ(N)` (via Mathlib `carmichael_mul` for coprime `p, q`). -/
theorem carmichael_pq_eq_lcm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    ArithmeticFunction.Carmichael (p * q) = Nat.lcm (p - 1) (q - 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [ArithmeticFunction.carmichael_mul hcop, carmichael_prime hp hp2, carmichael_prime hq hq2]

/-- **★★★ EHNoWrap grounded in the ACTUAL Carmichael `λ(N)`.**  As `ehNoWrap_of_maxorder_balanced`, but the
    maximal-order hypothesis is stated as `S.r = λ(N) = ArithmeticFunction.Carmichael S.N` (the genuine
    group-theoretic Carmichael function, not an ad-hoc `lcm`), with `S.N = p·q` for distinct odd primes.  So
    the residual is exactly "g has maximal order (`ord(g) = λ(N)`) + balanced primes + small `gcd(p−1,q−1)`" —
    the standard RSA hypotheses, each holding WHP but ASSUMED (the WHP proof is the §A gap). -/
theorem ehNoWrap_of_carmichael_balanced (S : EHWeldSetting) {p q a b c : ℕ}
    (hℓm : S.ℓ + 20 ≤ S.m)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hN : S.N = p * q) (hord : S.r = ArithmeticFunction.Carmichael S.N) (hp0 : 0 < p - 1)
    (hpbal : 2 ^ a ≤ p - 1) (hqbal : 2 ^ b ≤ q - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) ≤ 2 ^ c) (harith : c + (2 * S.m - 19) ≤ a + b) :
    EHNoWrap S := by
  refine ehNoWrap_of_maxorder_balanced S hℓm ?_ hp0 hpbal hqbal hgcd harith
  rw [hord, hN, carmichael_pq_eq_lcm hp hq hp2 hq2 hpq]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.le_lcm_of_gcd_mul_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.balanced_gcd_bound
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.ehNoWrap_of_maxorder_balanced
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.carmichael_prime
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.carmichael_pq_eq_lcm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.ehNoWrap_of_carmichael_balanced

end FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural
