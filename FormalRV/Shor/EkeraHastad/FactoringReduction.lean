import Mathlib.NumberTheory.PowModTotient
import Mathlib.Tactic.Ring
import FormalRV.Verifier.ProofGate

/-!
# Classical reduction behind Ekerå–Håstad factoring

This module proves that the public exponent `N + 1` agrees with the factor sum for a product of distinct
primes (`pow_semiprime_add_one_modEq`, `pow_semiprime_add_one_mod`); this is the classical reduction
behind the second modular base in Ekerå–Håstad factoring. It also proves injectivity of modular powers
under a bounded short-period guard (`unitOfCoprime_pow_ne_one_of_bounded_guard`,
`pow_mod_injOn_Iio_of_bounded_guard`, `modular_zpow_injOn_support`). It is independent of the quantum
program, its tables and its success probability.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.FactoringReduction

/-- Euler's theorem identifies the publicly computable second base with the factor-sum base. -/
theorem pow_semiprime_add_one_modEq (g p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q)) :
    Nat.ModEq (p * q) (g ^ (p * q + 1)) (g ^ (p + q)) := by
  have he : p * q + 1 = p + q + Nat.totient (p * q) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
      Nat.totient_prime hp, Nat.totient_prime hq]
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  change g ^ (p * q + 1) % (p * q) = g ^ (p + q) % (p * q)
  rw [he]
  exact Nat.pow_add_totient_mod_eq
    (lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hq.pos)) hg

/-- A natural-valued remainder form for the classical table constructor. -/
theorem pow_semiprime_add_one_mod (g p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q)) :
    g ^ (p * q + 1) % (p * q) = g ^ (p + q) % (p * q) :=
  pow_semiprime_add_one_modEq g p q hp hq hpq hg

/-- Excluding short periods separates all integer powers in any interval of that width. -/
theorem zpow_injOn_Ico_of_no_short_period {G : Type*} [Group G] (u : G) (S : Nat)
    (hperiod : ∀ t : Nat, 0 < t → t < S → u ^ t ≠ 1) (left : ℤ) :
    Set.InjOn (fun e : ℤ ↦ u ^ e) (Set.Ico left (left + S)) := by
  have hlt : ∀ x y : ℤ, left ≤ x → y < left + S → x < y → u ^ x ≠ u ^ y := by
    intro x y hx hy hxy heq
    let t := (y - x).toNat
    have ht : (t : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
    have ht0 : 0 < t := by omega
    have htS : t < S := by omega
    apply hperiod t ht0 htS
    rw [← zpow_natCast, ht, zpow_sub, ← heq, mul_inv_cancel]
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (hlt a b ha.1 hb.2 h hab)
  · exact h
  · exact False.elim (hlt b a hb.1 ha.2 h hab.symm)

/-- The natural-remainder guard is exactly a short-period exclusion for the modular unit. -/
theorem unitOfCoprime_pow_ne_one_of_bounded_guard (g N S : Nat)
    (hN : 1 < N) (hg : g.Coprime N)
    (hguard : ∀ t : Nat, t < S → t = 0 ∨ g ^ t % N ≠ 1)
    (t : Nat) (ht0 : 0 < t) (htS : t < S) :
    ZMod.unitOfCoprime g hg ^ t ≠ 1 := by
  intro h
  have hc := congrArg (fun u : (ZMod N)ˣ ↦ (u : ZMod N)) h
  have hm : g ^ t % N = 1 % N :=
    (ZMod.natCast_eq_natCast_iff' (g ^ t) 1 N).mp (by simpa using! hc)
  rw [Nat.mod_eq_of_lt hN] at hm
  rcases hguard t htS with hz | hn
  · omega
  · exact hn hm

/-- A table-friendly version: bounded natural exponents have distinct modular residues. -/
theorem pow_mod_injOn_Iio_of_bounded_guard (g N S : Nat)
    (hN : 1 < N) (hg : g.Coprime N)
    (hguard : ∀ t : Nat, t < S → t = 0 ∨ g ^ t % N ≠ 1) :
    Set.InjOn (fun e : Nat ↦ g ^ e % N) (Set.Iio S) := by
  intro a ha b hb hab
  change a < S at ha
  change b < S at hb
  have hc : (g : ZMod N) ^ a = (g : ZMod N) ^ b := by
    simpa using! (ZMod.natCast_eq_natCast_iff' (g ^ a) (g ^ b) N).mpr hab
  have hu : ZMod.unitOfCoprime g hg ^ a = ZMod.unitOfCoprime g hg ^ b := by
    apply Units.ext
    simpa using! hc
  have he := zpow_injOn_Ico_of_no_short_period (ZMod.unitOfCoprime g hg) S
    (unitOfCoprime_pow_ne_one_of_bounded_guard g N S hN hg hguard) 0
    (show (a : ℤ) ∈ Set.Ico 0 (0 + (S : ℤ)) by constructor <;> omega)
    (show (b : ℤ) ∈ Set.Ico 0 (0 + (S : ℤ)) by constructor <;> omega)
    (by simpa using! hu)
  exact_mod_cast he

/-- The source's finite guard separates all modular labels in the full signed support.
The width includes both the first exponent and the entire negative second-exponent span. -/
theorem modular_zpow_injOn_support (g N Q L d : Nat)
    (hN : 1 < N) (hg : g.Coprime N)
    (hguard : ∀ t : Nat, t < Q + d * (L - 1) → t = 0 ∨ g ^ t % N ≠ 1) :
    Set.InjOn (fun e : ℤ ↦ ((ZMod.unitOfCoprime g hg ^ e : (ZMod N)ˣ) : ZMod N))
      (Set.Ico (-((d * (L - 1) : Nat) : ℤ)) (Q : ℤ)) := by
  have hinj := zpow_injOn_Ico_of_no_short_period (ZMod.unitOfCoprime g hg)
    (Q + d * (L - 1))
    (unitOfCoprime_pow_ne_one_of_bounded_guard g N _ hN hg hguard)
    (-((d * (L - 1) : Nat) : ℤ))
  have hend : -((d * (L - 1) : Nat) : ℤ) + (Q + d * (L - 1) : Nat) = (Q : ℤ) := by
    push_cast
    omega
  rw [hend] at hinj
  intro a ha b hb hab
  exact hinj ha hb (Units.ext hab)

/-- Every exponent `A-d*B` used by the two-register oracle lies in the guarded interval. -/
theorem power_product_exponent_mem_support (Q L d A B : Nat)
    (hA : A < Q) (hB : B < L) :
    (A : ℤ) - (d : ℤ) * B ∈ Set.Ico (-((d * (L - 1) : Nat) : ℤ)) (Q : ℤ) := by
  have hBL : B ≤ L - 1 := by omega
  have hm := Nat.mul_le_mul_left d hBL
  have hmZ : (d : ℤ) * B ≤ ((d * (L - 1) : Nat) : ℤ) := by exact_mod_cast hm
  constructor
  · omega
  · have hpos : 0 ≤ (d : ℤ) * B := by positivity
    omega

#verify_clean pow_semiprime_add_one_modEq
#verify_clean pow_semiprime_add_one_mod
#verify_clean zpow_injOn_Ico_of_no_short_period
#verify_clean unitOfCoprime_pow_ne_one_of_bounded_guard
#verify_clean pow_mod_injOn_Iio_of_bounded_guard
#verify_clean modular_zpow_injOn_support
#verify_clean power_product_exponent_mem_support

end FormalRV.Shor.EkeraHastad.FactoringReduction
