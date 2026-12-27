import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Inverse
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue
import FormalRV.Verifier.ProofGate

/-!
# Arithmetic meaning of the reversible reduction loop

This module gives the arithmetic meaning of the reversible reduction loop: the high bits retain its
reversible history and the low `cl` bits hold the ordinary remainder. `step_low` reduces the active low
word by its threshold, `loop_low_invariant` maintains a shrinking remainder window that preserves the
input's residue, and `loop_low_eq_remainder` shows that the low word supplied to modular exponentiation
is exactly `x0 % md`; `source_low_eq_remainder` connects this to the expression in `gLoop2`'s parsed
postcondition. `reduction_preserves_power` shows that reducing the exponent preserves modular powering
whenever the declared modulus is a period, a law the prime table's Fermat theorem supplies.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.Loop2Reduction
open Loop2Arith Loop2Inverse

/-- One division step reduces the active low word by its threshold. -/
theorem step_low (cl md x n : Nat) (ht0 : 0 < l2thrNat cl md n)
    (ht : l2thrNat cl md n < 2 ^ n)
    (hx : x % 2 ^ (n + 1) < 2 * l2thrNat cl md n) :
    loop2StepNat cl md x n % 2 ^ n =
      (x % 2 ^ (n + 1)) % l2thrNat cl md n := by
  let M := 2 ^ n
  let t := l2thrNat cl md n
  let a := x % 2 ^ (n + 1)
  let y := l2subNat cl md x n
  have hM : 0 < M := Nat.two_pow_pos n
  have hpow : 2 ^ (n + 1) = 2 * M := by simp [M, pow_succ, Nat.mul_comm]
  have htM : t < M := ht
  have ha : a < 2 * t := hx
  have hy : y % (2 * M) = (a + 2 * M - t) % (2 * M) := by
    rw [← hpow]
    dsimp only [y]
    rw [l2sub_lowRepl, lowRepl_mod _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    rw [hpow, Nat.mod_eq_of_lt (by omega : l2thrNat cl md n < 2 * M)]
    simp only [a, t, hpow]
  have hbit : y.testBit n = decide (y % (2 * M) / M % 2 = 1) := by
    have h := Nat.testBit_mod_two_pow y (n + 1) n
    simp only [show n < n + 1 by omega, decide_true, Bool.true_and] at h
    rw [← h, Nat.testBit_eq_decide_div_mod_eq, hpow]
  have hym : y % M = (y % (2 * M)) % M := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M 2)]
  change l2fixNat cl md y n % M = a % t
  by_cases hsmall : a < t
  · have hy2 : y % (2 * M) = a + 2 * M - t := by
      rw [hy, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (a + 2 * M - t) / M = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hb : y.testBit n = true := by rw [hbit, hy2, hdiv]; decide
    rw [l2fix_pos _ _ _ _ hb, lowRepl_mod _ _ _ (Nat.mod_lt _ hM), hym, hy2]
    have hrem : (a + 2 * M - t) % M = a + M - t := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ a + 2 * M - t)]
      rw [show a + 2 * M - t - M = a + M - t by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrem, show a + M - t + l2thrNat cl md n = a + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a < M), Nat.mod_eq_of_lt hsmall]
  · have hy2 : y % (2 * M) = a - t := by
      rw [hy]
      rw [Nat.mod_eq_sub_mod (by omega : 2 * M ≤ a + 2 * M - t)]
      rw [show a + 2 * M - t - 2 * M = a - t by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : (a - t) / M = 0 := Nat.div_eq_of_lt (by omega)
    have hb : y.testBit n = false := by rw [hbit, hy2, hdiv]; decide
    rw [l2fix_neg _ _ _ _ hb, hym, hy2, Nat.mod_eq_of_lt (by omega : a - t < M)]
    rw [Nat.mod_eq_sub_mod (by omega : t ≤ a), Nat.mod_eq_of_lt (by omega : a - t < t)]

/-- The descending loop maintains a shrinking remainder window and preserves
the residue of the input. Its high history bits do not enter the next window. -/
theorem loop_low_invariant (D cl md x0 : Nat) (hcl : cl ≤ D) (hmd0 : 0 < md)
    (hmd : md < 2 ^ cl) (hx : x0 < md * 2 ^ (D - cl)) :
    ∀ k ≤ D - cl,
      let x := (List.range k).foldl (fun x j ↦ loop2StepNat cl md x (D - 1 - j)) x0
      x % 2 ^ (D - k) < md * 2 ^ (D - k - cl) ∧
        (x % 2 ^ (D - k)) % md = x0 % md := by
  intro k
  induction k with
  | zero =>
    intro _
    have hcap : md * 2 ^ (D - cl) < 2 ^ D := by
      calc md * 2 ^ (D - cl) < 2 ^ cl * 2 ^ (D - cl) :=
          Nat.mul_lt_mul_of_pos_right hmd (Nat.two_pow_pos _)
        _ = 2 ^ D := by rw [← pow_add, Nat.add_sub_of_le hcl]
    simpa only [List.range_zero, List.foldl_nil, Nat.sub_zero,
      Nat.mod_eq_of_lt (hx.trans hcap)] using! And.intro hx (rfl : x0 % md = x0 % md)
  | succ k ih =>
    intro hk
    obtain ⟨hb, hr⟩ := ih (by omega)
    let x := (List.range k).foldl (fun x j ↦ loop2StepNat cl md x (D - 1 - j)) x0
    let n := D - 1 - k
    have hn : cl ≤ n := by dsimp [n]; omega
    have hnk : D - k = n + 1 := by dsimp [n]; omega
    have hnks : D - (k + 1) = n := by dsimp [n]; omega
    have hthreshold : 2 * l2thrNat cl md n = md * 2 ^ (D - k - cl) := by
      rw [hnk, show n + 1 - cl = (n - cl) + 1 by omega, pow_succ]
      unfold l2thrNat
      ring
    have hstep := step_low cl md x n
      (by unfold l2thrNat; positivity)
      (thr_lt_of_modulus_lt cl md n hn hmd)
      (by rw [hthreshold, ← hnk]; exact hb)
    have htpos : 0 < l2thrNat cl md n := by unfold l2thrNat; positivity
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hnks]
    change loop2StepNat cl md x n % 2 ^ n < md * 2 ^ (n - cl) ∧
      (loop2StepNat cl md x n % 2 ^ n) % md = x0 % md
    rw [hstep]
    refine ⟨Nat.mod_lt _ htpos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ (by unfold l2thrNat; exact dvd_mul_right md _), ← hnk]
    exact hr

/-- The low word supplied to modular exponentiation is exactly `x0 % md`.
This adds the arithmetic interpretation missing from the existing loop-body row. -/
theorem loop_low_eq_remainder (D cl md x0 : Nat) (hcl : cl ≤ D) (hmd0 : 0 < md)
    (hmd : md < 2 ^ cl) (hx : x0 < md * 2 ^ (D - cl)) :
    ((List.range (D - cl)).foldl
      (fun x j ↦ loop2StepNat cl md x (D - 1 - j)) x0) % 2 ^ cl = x0 % md := by
  have h := loop_low_invariant D cl md x0 hcl hmd0 hmd hx (D - cl) le_rfl
  simp only [Nat.sub_sub_self hcl, Nat.sub_self, pow_zero, Nat.mul_one] at h
  rw [Nat.mod_eq_of_lt h.1] at h
  exact h.2

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)

/-- Connect the arithmetic invariant to the very expression in `gLoop2`'s
parsed postcondition, at the evaluator depth required by its recurrence. -/
theorem source_low_eq_remainder (F : Nat) (c : Ctx) (D cl md x0 : Nat)
    (hD : c.lookupVar "D" = (D : ℂ)) (hclv : c.lookupVar "cl" = (cl : ℂ))
    (hmdv : c.lookupVar "modulus" = (md : ℂ)) (hxv : c.lookupVar "x0" = (x0 : ℂ))
    (hcl : cl ≤ D) (hmd0 : 0 < md) (hmd : md < 2 ^ cl)
    (hx : x0 < md * 2 ^ (D - cl)) :
    SExpr.evalF gDefs (2 * (D - cl) + F + 6) c
      (.mod (.app "pyLoop2" [.var "D", .var "cl", .var "modulus", .var "x0"])
        (.pow (.lit 2) (.var "cl"))) = ((x0 % md : Nat) : ℂ) := by
  have h := Loop2LoopValue.gPyLoop2_value F c _ _ _ _ D cl md x0
    (valN_var _ _ _ _ _ hD) (valN_var _ _ _ _ _ hclv)
    (valN_var _ _ _ _ _ hmdv) (valN_var _ _ _ _ _ hxv) hcl
  have hm := valN_mod gDefs (2 * (D - cl) + F + 6) c _ _ _ (2 ^ cl) h
    (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hclv))
    (Nat.two_pow_pos cl)
  simpa only [loop_low_eq_remainder D cl md x0 hcl hmd0 hmd hx] using! hm

/-- Reducing the exponent preserves modular powering whenever the declared
modulus is a period. The prime table's Fermat theorem supplies this period law. -/
theorem reduction_preserves_power (D cl md x0 b p : Nat) (hcl : cl ≤ D)
    (hmd0 : 0 < md) (hmd : md < 2 ^ cl) (hx : x0 < md * 2 ^ (D - cl))
    (hperiod : b ^ md % p = 1) :
    b ^ (((List.range (D - cl)).foldl
      (fun x j ↦ loop2StepNat cl md x (D - 1 - j)) x0) % 2 ^ cl) % p = b ^ x0 % p := by
  rw [loop_low_eq_remainder D cl md x0 hcl hmd0 hmd hx]
  symm
  calc b ^ x0 % p = (b ^ (x0 % md) * (b ^ md) ^ (x0 / md)) % p := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = b ^ (x0 % md) % p := by
        rw [Nat.mul_mod, Nat.pow_mod (b ^ md), hperiod, one_pow,
          ← Nat.mul_mod, Nat.mul_one]

#verify_clean step_low
#verify_clean loop_low_invariant
#verify_clean loop_low_eq_remainder
#verify_clean source_low_eq_remainder
#verify_clean reduction_preserves_power
end FormalRV.Audit.Gidney2025.Loop2Reduction
