/-
  FormalRV.Shor.CFS.EHFactorRecovery — **ARROW (B) of the Ekerå–Håstad chain**: from the recovered
  `d = p+q−2` and the public `N = p·q` ALONE, COMPUTE a nontrivial divisor of `N`.

  ## Why this file exists (a real hole, not a refactor)

  `EkeraHastad.ekera_hastad_recovery` (`EkeraHastad.lean:53`) reads

      theorem ekera_hastad_recovery (p q d N : ℕ) (hd : d = p + q - 2) (hN : N = p * q)
          (hp : 2 ≤ p) (hq : 2 ≤ q) : p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p

  — `p` and `q` are universally quantified **INPUTS**.  It CERTIFIES identities about a
  factorisation you already hold; it never PRODUCES one.  Its docstring promises *"Solving the
  quadratic for `p` recovers the prime factors"*, and that step was formalized nowhere: a
  2026-08-03 audit walked every capstone (`ekera_success_to_factors`, `cfs_correctness_capstone`,
  `gidney25_welded_EH_end_to_end_*`, `ourEH_end_to_end`, `pinnacle_eh_rns_shor_succeeds`) and found
  each concludes a CONJUNCTION whose factoring half is `ekera_hastad_recovery` fed the raw
  hypotheses.  So no statement in the tree had the shape

      from `(d, N)` alone, produce `r` with `r ∣ N ∧ 1 < r ∧ r < N`.

  This file supplies exactly that, as a COMPUTABLE function plus its correctness theorem.

  ## The mathematics (elementary, and that is the point)

  `p` and `q` are the two roots of `X² − (d+2)X + N`, so with `S := d + 2 = p + q`:

      (q − p)² = (p + q)² − 4pq = S² − 4N     ⇒     q − p = √(S² − 4N)

  hence `p = (S − √(S² − 4N)) / 2` and `q = (S + √(S² − 4N)) / 2`, all in `ℕ` with `Nat.sqrt`
  exact because `S² − 4N` is a perfect square.  No irrationality, no rounding, no `Real`.

  ## Scope, stated honestly

  This is ARROW (B) only.  ARROW (A) — that the quantum shots plus lattice enumeration actually
  deliver `d = dlog_g(h)` — remains open and is carried as an assumption by every capstone; nothing
  here changes that.  What changes is that the CLASSICAL half is now an algorithm with a proof
  rather than a docstring.
-/
import FormalRV.Shor.CFS.ArithPrelude
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-! ## §1. The discriminant and the recovered factors -/

/-- `S = d + 2`.  Under `d = p+q−2` with `p,q ≥ 2` this is exactly `p + q` (the truncated
    subtraction in `d` is undone because `p + q ≥ 4 ≥ 2`). -/
def ehSum (d : Nat) : Nat := d + 2

/-- The discriminant `S² − 4N = (q − p)²`.  A perfect square whenever `(d, N)` really comes from a
    factorisation, which is why `Nat.sqrt` below is exact rather than a floor. -/
def ehDisc (d N : Nat) : Nat := ehSum d * ehSum d - 4 * N

/-- **The recovered smaller factor**, computed from `(d, N)` alone. -/
def ehFactor (d N : Nat) : Nat := (ehSum d - Nat.sqrt (ehDisc d N)) / 2

/-- **The recovered larger factor**, computed from `(d, N)` alone. -/
def ehCofactor (d N : Nat) : Nat := (ehSum d + Nat.sqrt (ehDisc d N)) / 2

/-! ## §2. The discriminant really is `(q − p)²` -/

/-- With `S = p + q` and `N = p·q`, the discriminant is the perfect square `(q − p)²`. -/
theorem ehDisc_eq (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q) :
    ehDisc (p + q - 2) (p * q) = (q - p) * (q - p) := by
  have hS : ehSum (p + q - 2) = p + q := by unfold ehSum; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpq          -- q = p + k
  subst hk
  rw [ehDisc, hS]
  have : p + (p + k) = 2 * p + k := by ring
  rw [this]
  have hkk : p + k - p = k := by omega
  rw [hkk]
  -- (2p + k)² − 4p(p+k) = k²
  have hexp : (2 * p + k) * (2 * p + k) = 4 * (p * (p + k)) + k * k := by ring
  omega

/-! ## §3. The recovery theorems -/

/-- **`ehFactor` recovers `p`** — from `d` and `N` only.  This is the statement
    `ekera_hastad_recovery` was missing: the factor is an OUTPUT. -/
theorem ehFactor_eq (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q) :
    ehFactor (p + q - 2) (p * q) = p := by
  have hS : ehSum (p + q - 2) = p + q := by unfold ehSum; omega
  rw [ehFactor, hS, ehDisc_eq p q hp hq hpq, Nat.sqrt_eq]
  omega

/-- **`ehCofactor` recovers `q`.** -/
theorem ehCofactor_eq (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q) :
    ehCofactor (p + q - 2) (p * q) = q := by
  have hS : ehSum (p + q - 2) = p + q := by unfold ehSum; omega
  rw [ehCofactor, hS, ehDisc_eq p q hp hq hpq, Nat.sqrt_eq]
  omega

/-- **THE ARROW THE CHAIN WAS MISSING** — from `(d, N)` alone, a NONTRIVIAL DIVISOR of `N`.

    Read the conclusion carefully: `ehFactor d N` mentions only `d` and `N`, both public.  `p` and
    `q` appear only in the hypotheses, which say "`(d, N)` came from SOME factorisation".  That is
    the difference between certifying a factorisation and computing one. -/
theorem eh_recovers_a_nontrivial_divisor (p q d N : Nat)
    (hd : d = p + q - 2) (hN : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q) :
    ehFactor d N ∣ N ∧ 1 < ehFactor d N ∧ ehFactor d N < N := by
  subst hd; subst hN
  rw [ehFactor_eq p q hp hq hpq]
  refine ⟨Dvd.intro q rfl, by omega, ?_⟩
  calc p = p * 1 := by ring
    _ < p * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- The two recovered values multiply back to `N` — so the caller gets the WHOLE factorisation,
    not just one side. -/
theorem eh_recovery_is_a_factorisation (p q d N : Nat)
    (hd : d = p + q - 2) (hN : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q) :
    ehFactor d N * ehCofactor d N = N := by
  subst hd; subst hN
  rw [ehFactor_eq p q hp hq hpq, ehCofactor_eq p q hp hq hpq]

/-! ## §4. ★ NON-VACUITY — the function computes, and it discriminates

`#guard`s, not theorems, so they cost nothing at elaboration but fail the build if the arithmetic
drifts.  Without these the section above would be satisfied by a `p` that is never evaluated. -/

-- A real RSA-shaped instance: N = 3599 = 59 · 61, d = 59 + 61 − 2 = 118.
#guard ehFactor 118 3599 == 59
#guard ehCofactor 118 3599 == 61
#guard ehFactor 118 3599 * ehCofactor 118 3599 == 3599

-- The repo's standing example N = 15 = 3 · 5, d = 6.
#guard ehFactor 6 15 == 3
#guard ehCofactor 6 15 == 5

-- ★ NEGATIVE CONTROL, ATTRIBUTABLE: a WRONG `d` does not yield a divisor.  Without this the
-- theorem above could be read as "any `d` works", which is exactly the vacuity to exclude.
#guard ¬ (ehFactor 119 3599 ∣ 3599)

-- ★ ...and the recovery is NOT secretly `Nat.sqrt N`.  ⚠ At the BALANCED instance 3599 = 59·61 it
-- coincidentally IS (`Nat.sqrt 3599 = 59`), which is exactly why a balanced example cannot serve as
-- this control.  Use an UNBALANCED one: 303 = 3·101, d = 102, `Nat.sqrt 303 = 17 ≠ 3`.
#guard ehFactor 102 303 == 3
#guard ehCofactor 102 303 == 101
#guard ehFactor 102 303 != Nat.sqrt 303

/-! ## §5. Verifier gate -/

#verify_clean ehDisc_eq
#verify_clean ehFactor_eq
#verify_clean ehCofactor_eq
#verify_clean eh_recovers_a_nontrivial_divisor
#verify_clean eh_recovery_is_a_factorisation

end FormalRV.CFS
