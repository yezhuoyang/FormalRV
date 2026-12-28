import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Final
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.PrepareRunwaysRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Prefix

/-!
# Statements 1-5 of `ge2021Ideal` with runways: prepared cosets and exponentiation

This module proves `rw_prefix`: the two runway preparations, the exponent Hadamards and `X(ctrl)`
give `Σ x ∈ ixSet(P·cm, n)  hadS(P·cm)²·hadS(n) |rtw(x.2, cosetEnc 1 x.1.1, cosetEnc 0 x.1.2)⟩`
(`rwU4`, `rwV4`). The mod-exp row admits these words and writes the actual register pair of `physT`
with its records clear; each call enters only through its row's pair action.
-/

set_option autoImplicit false

/-! ## `ge2021Ideal` with runways, statements 1-5: the prepared cosets and the exponentiation

The two runway preparations, the exponent Hadamards and `X(ctrl)` give
`Σ x ∈ ixSet(P·cm, n)  hadS(P·cm)²·hadS(n) |rtw(x.2, cosetEnc 1 x.1.1, cosetEnc 0 x.1.2)⟩`.
The mod-exp row admits these words and writes the actual register pair of `physT`, its records
clear. Each call enters only through its row's pair action. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Audit.Shared.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### Bits of the register-triple words -/

/-- the prepared word: coset `x.1.1` of `1`, coset `x.1.2` of `0`, exponent `x.2` -/
def rwU4 (G cm P N pb wb xw n ctrl : Nat) (x : (Nat × Nat) × Nat) : Nat :=
  rtwN pb wb xw n ctrl (P * (G + cm)) (x.2, cosetEnc G cm P N 1 x.1.1, cosetEnc G cm P N 0 x.1.2)

/-- the prepared state -/
noncomputable def rwV4 (dim G cm P N pb wb xw n ctrl : Nat) : Vec dim :=
  ∑ x ∈ ixSet (P * cm) n, topB4 (P * cm) n • word dim (rwU4 G cm P N pb wb xw n ctrl x)

theorem rtw_lt' {dim pb wb xw n ctrl PL : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw)
    (hxc : xw + n ≤ ctrl) (hcd : ctrl < dim) (t : Nat × Nat × Nat) :
    rtwN pb wb xw n ctrl PL t < 2 ^ dim := rtw_lt hpw hwx hxc hcd t

/-! ### Statements 1-4 -/

theorem prZ0N_zero (bits cm G reg acc add : Nat) : prZ0N bits cm G reg acc add 0 = 0 := by
  simp only [prZ0N, prepZeroN_zero, setRegN_zero_zero]

theorem cosetEnc_prep (G cm P N k t : Nat) :
    rwEncN G cm P (k + t % 2 ^ cm * N) (t / 2 ^ cm) = cosetEnc G cm P N k t := by
  unfold cosetEnc
  rw [Nat.shiftRight_eq_div_pow]

/-- statements 1-4 from the preparations', Hadamards' and gate's actions -/
theorem rw_prefix {dim bits cm N G pb wb acc add xw n ctrl : Nat}
    (hpw : pb + (bits + G - 1) / G * (G + cm) ≤ wb)
    (hwa : wb + (bits + G - 1) / G * (G + cm) ≤ acc) (hacc : acc + bits + cm ≤ add)
    (hwx : wb + (bits + G - 1) / G * (G + cm) ≤ xw) (hxc : xw + n ≤ ctrl) (hcd : ctrl < dim)
    (hfitPL : bits + cm ≤ (bits + G - 1) / G * (G + cm)) (C1 C2 C3 C4 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prZ0N bits cm G pb acc add z) (prOut dim bits cm G N 1 pb acc add))
    (p2 : PairAction C2 (fun z ↦ prZ0N bits cm G wb acc add z) (prOut dim bits cm G N 0 wb acc add))
    (p3 : PairAction C3 (fun z ↦ setRegN z xw n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z xw n x)))
    (e4 : Nat → Nat) (p4 : PairAction C4 id (fun z ↦ word dim (e4 z)))
    (he4 : ∀ z, z.testBit ctrl = false → e4 z = setRegN z ctrl 1 1) :
    c_eval C4 (c_eval C3 (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ)))) =
      rwV4 dim G cm ((bits + G - 1) / G) N pb wb xw n ctrl *
        (rwV4 dim G cm ((bits + G - 1) / G) N pb wb xw n ctrl)ᴴ := by
  set P := (bits + G - 1) / G with hPd
  set PL := P * (G + cm) with hPL
  have hdim : 0 < 2 ^ dim := Nat.two_pow_pos dim
  set u1 : Nat → Nat := fun j ↦ setRegN 0 pb PL (cosetEnc G cm P N 1 j) with hu1
  set u2 : Nat × Nat → Nat := fun p ↦ setRegN (u1 p.1) wb PL (cosetEnc G cm P N 0 p.2) with hu2
  set u3 : (Nat × Nat) × Nat → Nat := fun x ↦ setRegN (u2 x.1) xw n x.2 with hu3
  have b1 : ∀ j q, (u1 j).testBit q =
      if pb ≤ q ∧ q < pb + PL then (cosetEnc G cm P N 1 j).testBit (q - pb) else false :=
    fun j q ↦ by simp only [hu1, testBit_setRegN, Nat.zero_testBit]
  have b2 : ∀ p q, (u2 p).testBit q = if wb ≤ q ∧ q < wb + PL then
      (cosetEnc G cm P N 0 p.2).testBit (q - wb) else (u1 p.1).testBit q :=
    fun p q ↦ by simp only [hu2, testBit_setRegN]
  have b3 : ∀ x q, (u3 x).testBit q = if xw ≤ q ∧ q < xw + n then x.2.testBit (q - xw)
      else (u2 x.1).testBit q := fun x q ↦ by simp only [hu3, testBit_setRegN]
  have lt1 : ∀ j, u1 j < 2 ^ dim := fun j ↦ setRegN_lt hdim (by omega)
  have lt2 : ∀ p, u2 p < 2 ^ dim := fun p ↦ setRegN_lt (lt1 _) (by omega)
  have lt3 : ∀ x, u3 x < 2 ^ dim := fun x ↦ setRegN_lt (lt2 _) (by omega)
  have fixP : ∀ j, prepZeroN (bits + cm) wb acc add (u1 j) = u1 j := fun j ↦ by
    unfold prepZeroN
    rw [setRegN_zero_self (fun S
      hS ↦ by rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN,
      ite_eq_right (by omega), b1, ite_eq_right (by omega)]), setRegN_zero_self (fun S hS ↦ by
        rw [testBit_setRegN, ite_eq_right (by omega), b1, ite_eq_right (by omega)]),
      setRegN_zero_self (fun S hS ↦ by rw [b1, ite_eq_right (by omega)])]
  have fix2 : ∀ j, prZ0N bits cm G wb acc add (u1 j) = u1 j := fun j ↦ by
    unfold prZ0N
    rw [fixP, setRegN_zero_self (fun S hS ↦ by rw [b1, ite_eq_right (by omega)])]
  have fix3 : ∀ p, setRegN (u2 p) xw n 0 = u2 p := fun p ↦
    setRegN_zero_self (fun S hS ↦ by rw [b2, ite_eq_right (by omega), b1, ite_eq_right (by omega)])
  have fix4 : ∀ x, (u3 x).testBit ctrl = false := fun x ↦ by
    rw [b3, ite_eq_right (by omega), b2, ite_eq_right (by omega), b1, ite_eq_right (by omega)]
  -- statement 1
  have s1 := p1 0 0 hdim hdim
  simp only [prZ0N_zero] at s1
  -- statement 2
  have s2 := p2.on_sum (Finset.range (2 ^ (P * cm))) (fun _ ↦ hadS (P * cm)) u1
    (fun j _ ↦ ⟨lt1 j, fix2 j⟩)
  beta_reduce at s2
  -- statement 3
  have s3 := p3.on_sum (Finset.range (2 ^ (P * cm)) ×ˢ Finset.range (2 ^ (P * cm)))
    (fun _ ↦ hadS (P * cm) * hadS (P * cm)) u2 (fun p _ ↦ ⟨lt2 p, fix3 p⟩)
  beta_reduce at s3
  -- statement 4
  have s4 := p4.on_sum (ixSet (P * cm) n) (fun _ ↦ hadS (P * cm) * hadS (P * cm) * hadS n) u3
    (fun x _ ↦ ⟨lt3 x, rfl⟩)
  beta_reduce at s4
  have v1 : prOut dim bits cm G N 1 pb acc add 0 =
      ∑ j ∈ Finset.range (2 ^ (P * cm)), hadS (P * cm) • word dim (u1 j) := by
    unfold prOut prOutN
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [prepZeroN_zero, cosetEnc_prep]
  have v2 : ∑ j ∈ Finset.range (2 ^ (P * cm)), hadS (P * cm) •
      prOut dim bits cm G N 0 wb acc add (u1 j) =
      ∑ p ∈ Finset.range (2 ^ (P * cm)) ×ˢ Finset.range (2 ^ (P * cm)),
        (hadS (P * cm) * hadS (P * cm)) • word dim (u2 p) := by
    have h := sum_smul_smul_sum (dim := dim) (Finset.range (2 ^ (P * cm)))
      (Finset.range (2 ^ (P * cm))) (hadS (P * cm)) (hadS (P * cm)) (fun j k ↦ word dim (u2 (j, k)))
    rw [← h]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    unfold prOut prOutN
    congr 2
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [fixP, cosetEnc_prep]
  have v3 : ∑ p ∈ Finset.range (2 ^ (P * cm)) ×ˢ Finset.range (2 ^ (P * cm)),
      (hadS (P * cm) * hadS (P * cm)) •
        (hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN (u2 p) xw n x)) =
      ∑ x ∈ ixSet (P * cm) n, (hadS (P * cm) * hadS (P * cm) * hadS n) • word dim (u3 x) :=
    sum_smul_smul_sum _ _ _ _ (fun p x ↦ word dim (setRegN (u2 p) xw n x))
  have v4 : ∑ x ∈ ixSet (P * cm) n, (hadS (P * cm) * hadS (P * cm) * hadS n) •
      word dim (e4 (u3 x)) = rwV4 dim G cm P N pb wb xw n ctrl := by
    unfold rwV4 topB4
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [he4 _ (fix4 x)]
    rfl
  rw [s1, v1, s2, v2, s3, v3, s4, v4]

end FormalRV.Audit.SharedGadgets.Runway

#verify_clean FormalRV.Audit.SharedGadgets.Runway.rw_prefix
