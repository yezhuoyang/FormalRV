import FormalRV.Shor.DiscreteLog.TwoRegister
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.Verifier.ProofGate
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The source's good-pair test denotes `Good`

An audit source states the good outcomes of the two-register discrete-logarithm algorithm as a
proposition-valued definition,

    define iqGood(r, d, n1, n2, j, k) = ∃ t < r . 0 < t
      ∧ (j = ((2^n1*t) // r) % 2^n1 ∨ j = (((2^n1*t) // r) + 1) % 2^n1)
      ∧ (k = ((2^n2*((d*t) % r)) // r) % 2^n2 ∨ k = (((2^n2*((d*t) % r)) // r) + 1) % 2^n2)

which the parser expands at its call site (`goodTest`).  The expanded test holds exactly when the
pair is `Good`: for a character `0 < t < r`, the first outcome is one of the two `n1`-bit
estimates on either side of `t/r`, the second one of the two `n2`-bit estimates on either side of
`(d·t mod r)/r` (`holds_goodTest_iff`).  These are evaluator lemmas for the source syntax.
-/

set_option autoImplicit false

namespace FormalRV.Shor.DiscreteLog

open FormalRV.QParamSpec.QParamSpec

/-- The estimate below the phase `T/R`, on `N` bits. -/
def nearLow (N T R : SExpr) : SExpr :=
  .mod (.fdiv (.mul (.pow (.lit 2) N) T) R) (.pow (.lit 2) N)

/-- The estimate above the phase `T/R`, on `N` bits. -/
def nearHigh (N T R : SExpr) : SExpr :=
  .mod (.add (.fdiv (.mul (.pow (.lit 2) N) T) R) (.lit 1)) (.pow (.lit 2) N)

/-- The parser-expanded shape of `iqGood(R, D, N1, N2, J, K)`. -/
def goodTest (R D N1 N2 J K : SExpr) : SProp' :=
  .exLt "t" R (.and (.cmp .lt (.lit 0) (.var "t"))
    (.and
      (.or (.cmp .eq J (nearLow N1 (.var "t") R)) (.cmp .eq J (nearHigh N1 (.var "t") R)))
      (.or (.cmp .eq K (nearLow N2 (.mod (.mul D (.var "t")) R) R))
        (.cmp .eq K (nearHigh N2 (.mod (.mul D (.var "t")) R) R)))))

/-- A power of two with a natural exponent. -/
theorem evalF_two_pow (de : DefEnv) (fuel : Nat) (c : Ctx) (E : SExpr) (e : ℕ)
    (he : SExpr.evalF de fuel c E = (e : ℂ)) :
    SExpr.evalF de fuel c (.pow (.lit 2) E) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, he, toI_natCast, zpow_natCast]
  norm_cast

/-- The two estimates on either side of `t/r`, in natural-number arithmetic. -/
theorem mem_nearest_iff (n t r y : ℕ) :
    y ∈ nearest n ((t : ℝ) / r) ↔
      y = 2 ^ n * t / r % 2 ^ n ∨ y = (2 ^ n * t / r + 1) % 2 ^ n := by
  have hfl : ⌊(2 : ℝ) ^ n * ((t : ℝ) / r)⌋₊ = 2 ^ n * t / r := by
    rw [← mul_div_assoc]
    have h : (2 : ℝ) ^ n * (t : ℝ) = ((2 ^ n * t : ℕ) : ℝ) := by push_cast; ring
    rw [h, Nat.floor_div_eq_div]
  unfold nearest
  rw [hfl, Finset.mem_insert, Finset.mem_singleton]

/-- **The expanded test is the good pair.**  The operands are read in the caller's context and
in the caller's with the bound variable `t` set. -/
theorem holds_goodTest_iff (de : DefEnv) (fuel : Nat) (c : Ctx) (R D N1 N2 J K : SExpr)
    (r d n1 n2 j k : Nat)
    (hR0 : SExpr.evalF de fuel c R = (r : ℂ))
    (hR : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) R = (r : ℂ))
    (hD : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) D = (d : ℂ))
    (hN1 : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) N1 = (n1 : ℂ))
    (hN2 : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) N2 = (n2 : ℂ))
    (hJ : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) J = (j : ℂ))
    (hK : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) K = (k : ℂ)) :
    SProp'.holds de fuel c (goodTest R D N1 N2 J K) ↔ Good r d n1 n2 (j, k) := by
  have hpow : ∀ (c' : Ctx) (E : SExpr) (e : ℕ), SExpr.evalF de fuel c' E = (e : ℂ) →
      SExpr.evalF de fuel c' (.pow (.lit 2) E) = ((2 ^ e : ℕ) : ℂ) :=
    fun c' E e he ↦ evalF_two_pow de fuel c' E e he
  have hav : ∀ i : ℕ, SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) (.var "t") = (i : ℂ) := by
    intro i
    simp [evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have hlow : ∀ (i : ℕ) (N T : SExpr) (n t : ℕ),
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) N = (n : ℂ) →
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) T = (t : ℂ) →
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) (nearLow N T R) =
        ((2 ^ n * t / r % 2 ^ n : ℕ) : ℂ) := fun i N T n t hN hT ↦
    evalF_mod_nat de fuel _ _ _ _ _ (Nat.two_pow_pos n)
      (evalF_fdiv_nat de fuel _ _ _ _ _ (evalF_mul_nat de fuel _ _ _ _ _ (hpow _ N n hN) hT)
        (hR i)) (hpow _ N n hN)
  have hhigh : ∀ (i : ℕ) (N T : SExpr) (n t : ℕ),
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) N = (n : ℂ) →
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) T = (t : ℂ) →
      SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) (nearHigh N T R) =
        (((2 ^ n * t / r + 1) % 2 ^ n : ℕ) : ℂ) := fun i N T n t hN hT ↦
    evalF_mod_nat de fuel _ _ _ _ _ (Nat.two_pow_pos n)
      (evalF_add_nat de fuel _ _ _ _ _
        (evalF_fdiv_nat de fuel _ _ _ _ _ (evalF_mul_nat de fuel _ _ _ _ _ (hpow _ N n hN) hT)
          (hR i)) (evalF_lit_any de fuel _ 1)) (hpow _ N n hN)
  have htoN : toN ((r : ℕ) : ℂ) = r := by simp [toN, toI]
  -- the body at the character `i`
  have hbody : ∀ i : ℕ, i < r →
      (SProp'.holds de fuel (c.withVar "t" (i : ℂ))
        (.and (.cmp .lt (.lit 0) (.var "t"))
          (.and
            (.or (.cmp .eq J (nearLow N1 (.var "t") R)) (.cmp .eq J (nearHigh N1 (.var "t") R)))
            (.or (.cmp .eq K (nearLow N2 (.mod (.mul D (.var "t")) R) R))
              (.cmp .eq K (nearHigh N2 (.mod (.mul D (.var "t")) R) R))))) ↔
        0 < i ∧ (j = 2 ^ n1 * i / r % 2 ^ n1 ∨ j = (2 ^ n1 * i / r + 1) % 2 ^ n1) ∧
          (k = 2 ^ n2 * (d * i % r) / r % 2 ^ n2 ∨
            k = (2 ^ n2 * (d * i % r) / r + 1) % 2 ^ n2)) := by
    intro i hir
    have hT2 : SExpr.evalF de fuel (c.withVar "t" (i : ℂ)) (.mod (.mul D (.var "t")) R) =
        ((d * i % r : ℕ) : ℂ) :=
      evalF_mod_nat de fuel _ _ _ _ _ (by omega)
        (evalF_mul_nat de fuel _ _ _ _ _ (hD i) (hav i)) (hR i)
    simp only [SProp'.holds, CmpOp.rel]
    rw [evalF_lit_any, hav i, hJ i, hK i, hlow i N1 _ n1 i (hN1 i) (hav i),
      hhigh i N1 _ n1 i (hN1 i) (hav i), hlow i N2 _ n2 _ (hN2 i) hT2,
      hhigh i N2 _ n2 _ (hN2 i) hT2]
    simp only [toI_natCast, Nat.cast_lt, Nat.cast_inj]
  simp only [goodTest, SProp'.holds]
  rw [hR0, htoN]
  unfold Good
  constructor
  · rintro ⟨i, hir, hb⟩
    obtain ⟨h0, h1, h2⟩ := (hbody i hir).mp hb
    exact ⟨i, h0, hir, (mem_nearest_iff n1 i r j).mpr h1,
      (mem_nearest_iff n2 (d * i % r) r k).mpr h2⟩
  · rintro ⟨i, h0, hir, h1, h2⟩
    exact ⟨i, hir, (hbody i hir).mpr
      ⟨h0, (mem_nearest_iff n1 i r j).mp h1, (mem_nearest_iff n2 (d * i % r) r k).mp h2⟩⟩

#verify_clean evalF_two_pow
#verify_clean mem_nearest_iff
#verify_clean holds_goodTest_iff

end FormalRV.Shor.DiscreteLog
