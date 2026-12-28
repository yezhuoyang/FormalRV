import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwPass
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the bad register indices of a runway multiplication

A register's full index `a < 2^(P*cm)` holds `P` base-`2^cm` digits (`digit`): the coset index, then
the `P - 1` runway digits. An index is bad for a multiplication of `n`-entry passes when its coset
index is below a floor `J0` (`0` for GE2021's runways, `J0 = 1`) or within `n` of the top, or a
runway digit is within `n` of the top. Each digit position lies in its bad set for the same fraction
of indices (`count_digit`), so at most `(P*n + J0)/2^cm` of all indices are bad: `count_badJ`, with
`count_bad` the case `J0 = 1`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

open scoped BigOperators

/-- a double sum over a mixed-radix index is the single sum -/
theorem sum_mixed {M : Type*} [AddCommMonoid M] (F : Nat → M) (A : Nat) :
    ∀ B, ∑ t ∈ Finset.range A, ∑ d ∈ Finset.range B, F (t + A * d) =
      ∑ u ∈ Finset.range (A * B), F u := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show A * (B + 1) = A * B + A by ring, Finset.sum_range_add, ← ih,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [Finset.sum_range_succ, Nat.add_comm t]

/-- digit `q` of an index, base `2^w` -/
def digit (w a q : Nat) : Nat := (a >>> (q * w)) % 2 ^ w

theorem digit_split {w lo q r : Nat} (hlo : lo < 2 ^ (q * w)) :
    digit w (lo + 2 ^ (q * w) * r) q = r % 2 ^ w := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- digit `q` of an index below `2^(k*w)` lies in `B` for exactly `|B|·2^((k-1)w)` indices -/
theorem count_digit (w k q : Nat) (hq : q < k) (B : Nat → Prop) [DecidablePred B] :
    ∑ a ∈ Finset.range (2 ^ (k * w)), (if B (digit w a q) then 1 else 0) =
      (∑ d ∈ Finset.range (2 ^ w), if B d then 1 else 0) * 2 ^ ((k - 1) * w) := by
  have hk : k * w = q * w + (w + (k - q - 1) * w) := by
    have : k = q + 1 + (k - q - 1) := by omega
    conv_lhs => rw [this]
    ring
  have hk1 : (k - 1) * w = q * w + (k - q - 1) * w := by
    have : k - 1 = q + (k - q - 1) := by omega
    rw [this, Nat.add_mul]
  rw [hk, pow_add, ← sum_mixed]
  have inner : ∀ lo ∈ Finset.range (2 ^ (q * w)),
      ∑ r ∈ Finset.range (2 ^ (w + (k - q - 1) * w)),
        (if B (digit w (lo + 2 ^ (q * w) * r) q) then 1 else 0) =
      (∑ d ∈ Finset.range (2 ^ w), if B d then 1 else 0) * 2 ^ ((k - q - 1) * w) := by
    intro lo hlo
    simp_rw [digit_split (Finset.mem_range.mp hlo)]
    rw [pow_add, ← sum_mixed]
    have h2 : ∀ d ∈ Finset.range (2 ^ w), ∑ hi ∈ Finset.range (2 ^ ((k - q - 1) * w)),
        (if B ((d + 2 ^ w * hi) % 2 ^ w) then 1 else 0) =
        (if B d then 1 else 0) * 2 ^ ((k - q - 1) * w) := by
      intro d hd
      simp_rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hd)]
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, smul_eq_mul, hk1,
    pow_add]
  ring

/-- the runway digits of the index's upper part are its digits `1..` -/
theorem rwDigit_ix (cm a p : Nat) : rwDigitN cm (a >>> cm) p = digit cm a (p + 1) := by
  unfold rwDigitN digit
  rw [← Nat.shiftRight_add, show cm + p * cm = (p + 1) * cm by ring]

/-- a bad index has some digit in its position's bad set (coset index below `J0`) -/
theorem bad_digitJ {P cm n a J0 : Nat} (h : ¬ GoodIxJ J0 P cm n a) :
    (digit cm a 0 < J0 ∨ 2 ^ cm ≤ digit cm a 0 + n) ∨
      ∃ p, p + 1 < P ∧ 2 ^ cm ≤ digit cm a (p + 1) + n := by
  unfold GoodIxJ Room at h
  have h0 : digit cm a 0 = a % 2 ^ cm := by simp [digit]
  rw [← h0] at h
  by_cases h1 : J0 ≤ digit cm a 0
  · by_cases h2 : digit cm a 0 + n < 2 ^ cm
    · right
      have : ¬ ∀ p, p + 1 < P → rwDigitN cm (a >>> cm) p + n < 2 ^ cm := fun h3 ↦ h ⟨h1, h2, h3⟩
      simp only [not_forall, not_lt] at this
      obtain ⟨p, hp, hp2⟩ := this
      exact ⟨p, hp, by rw [← rwDigit_ix]; exact hp2⟩
    · left; right; omega
  · left; left; omega

/-- a bad index has some digit in its position's bad set -/
theorem bad_digit {P cm n a : Nat} (h : ¬ GoodIx P cm n a) :
    (digit cm a 0 = 0 ∨ 2 ^ cm ≤ digit cm a 0 + n) ∨
      ∃ p, p + 1 < P ∧ 2 ^ cm ≤ digit cm a (p + 1) + n := by
  rcases bad_digitJ (J0 := 1) h with (h0 | h0) | h0
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inr h0)
  · exact Or.inr h0

theorem count_top (w n : Nat) :
    (∑ d ∈ Finset.range (2 ^ w), if 2 ^ w ≤ d + n then 1 else 0) ≤ n := by
  calc (∑ d ∈ Finset.range (2 ^ w), if 2 ^ w ≤ d + n then 1 else 0)
      = ((Finset.range (2 ^ w)).filter (fun d ↦ 2 ^ w ≤ d + n)).card := by
        rw [Finset.card_filter]
    _ ≤ (Finset.Ico (2 ^ w - n) (2 ^ w)).card := by
        apply Finset.card_le_card
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd
        simp only [Finset.mem_Ico]
        omega
    _ ≤ n := by rw [Nat.card_Ico]; omega

theorem count_zero_top (w n : Nat) :
    (∑ d ∈ Finset.range (2 ^ w), if d = 0 ∨ 2 ^ w ≤ d + n then 1 else 0) ≤ n + 1 := by
  calc (∑ d ∈ Finset.range (2 ^ w), if d = 0 ∨ 2 ^ w ≤ d + n then 1 else 0)
      ≤ ∑ d ∈ Finset.range (2 ^ w),
          ((if d = 0 then 1 else 0) + if 2 ^ w ≤ d + n then 1 else 0) :=
        Finset.sum_le_sum (fun d _ ↦ by split_ifs <;> simp_all)
    _ = (∑ d ∈ Finset.range (2 ^ w), if d = 0 then 1 else 0) +
          ∑ d ∈ Finset.range (2 ^ w), if 2 ^ w ≤ d + n then 1 else 0 :=
        Finset.sum_add_distrib
    _ ≤ 1 + n := by
        apply Nat.add_le_add _ (count_top w n)
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp
    _ = n + 1 := Nat.add_comm _ _

theorem count_low_top (w n J0 : Nat) :
    (∑ d ∈ Finset.range (2 ^ w), if d < J0 ∨ 2 ^ w ≤ d + n then 1 else 0) ≤ n + J0 := by
  calc (∑ d ∈ Finset.range (2 ^ w), if d < J0 ∨ 2 ^ w ≤ d + n then 1 else 0)
      ≤ ∑ d ∈ Finset.range (2 ^ w),
          ((if d < J0 then 1 else 0) + if 2 ^ w ≤ d + n then 1 else 0) :=
        Finset.sum_le_sum (fun d _ ↦ by split_ifs <;> simp_all)
    _ = (∑ d ∈ Finset.range (2 ^ w), if d < J0 then 1 else 0) +
          ∑ d ∈ Finset.range (2 ^ w), if 2 ^ w ≤ d + n then 1 else 0 :=
        Finset.sum_add_distrib
    _ ≤ J0 + n := by
        apply Nat.add_le_add _ (count_top w n)
        rw [← Finset.card_filter]
        calc ((Finset.range (2 ^ w)).filter (fun d ↦ d < J0)).card
            ≤ (Finset.range J0).card := Finset.card_le_card (fun d hd ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; exact hd.2)
          _ = J0 := Finset.card_range J0
    _ = n + J0 := Nat.add_comm _ _

open Classical in
/-- at most `(P*n + J0)·2^((P-1)cm)` of the `2^(P*cm)` register indices are bad when the
coset index must be at least `J0` -/
theorem count_badJ (P cm n J0 : Nat) (hP : 0 < P) :
    ∑ a ∈ Finset.range (2 ^ (P * cm)), (if GoodIxJ J0 P cm n a then 0 else 1) ≤
      (P * n + J0) * 2 ^ ((P - 1) * cm) := by
  classical
  have hle : ∀ a, (if GoodIxJ J0 P cm n a then 0 else 1) ≤
      (if digit cm a 0 < J0 ∨ 2 ^ cm ≤ digit cm a 0 + n then 1 else 0) +
        ∑ p ∈ Finset.range (P - 1), (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0) := by
    intro a
    by_cases hg : GoodIxJ J0 P cm n a
    · simp [hg]
    · rw [ite_eq_right hg]
      rcases bad_digitJ hg with h0 | ⟨p, hp, hp2⟩
      · rw [ite_eq_left h0]; omega
      · have : 1 ≤ ∑ p ∈ Finset.range (P - 1),
            (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0) := by
          calc 1 = (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0) := by rw [ite_eq_left hp2]
            _ ≤ _ := Finset.single_le_sum (f := fun p ↦
                (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        omega
  calc ∑ a ∈ Finset.range (2 ^ (P * cm)), (if GoodIxJ J0 P cm n a then 0 else 1)
      ≤ ∑ a ∈ Finset.range (2 ^ (P * cm)),
          ((if digit cm a 0 < J0 ∨ 2 ^ cm ≤ digit cm a 0 + n then 1 else 0) +
            ∑ p ∈ Finset.range (P - 1),
              (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0)) :=
        Finset.sum_le_sum (fun a _ ↦ hle a)
    _ = (∑ a ∈ Finset.range (2 ^ (P * cm)),
          (if digit cm a 0 < J0 ∨ 2 ^ cm ≤ digit cm a 0 + n then 1 else 0)) +
        ∑ p ∈ Finset.range (P - 1), ∑ a ∈ Finset.range (2 ^ (P * cm)),
          (if 2 ^ cm ≤ digit cm a (p + 1) + n then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (∑ d ∈ Finset.range (2 ^ cm), if d < J0 ∨ 2 ^ cm ≤ d + n then 1 else 0) *
          2 ^ ((P - 1) * cm) +
        ∑ p ∈ Finset.range (P - 1),
          (∑ d ∈ Finset.range (2 ^ cm), if 2 ^ cm ≤ d + n then 1 else 0) *
            2 ^ ((P - 1) * cm) := by
        rw [count_digit cm P 0 hP (fun d ↦ d < J0 ∨ 2 ^ cm ≤ d + n)]
        congr 1
        exact Finset.sum_congr rfl (fun p hp ↦
          count_digit cm P (p + 1) (by have := Finset.mem_range.mp hp; omega)
            (fun d ↦ 2 ^ cm ≤ d + n))
    _ ≤ (n + J0) * 2 ^ ((P - 1) * cm) + ∑ _p ∈ Finset.range (P - 1), n * 2 ^ ((P - 1) * cm) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (count_low_top cm n J0))
          (Finset.sum_le_sum (fun _ _ ↦ Nat.mul_le_mul_right _ (count_top cm n)))
    _ = (P * n + J0) * 2 ^ ((P - 1) * cm) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring

open Classical in
/-- at most `(P*n + 1)·2^((P-1)cm)` of the `2^(P*cm)` register indices are bad -/
theorem count_bad (P cm n : Nat) (hP : 0 < P) :
    ∑ a ∈ Finset.range (2 ^ (P * cm)), (if GoodIx P cm n a then 0 else 1) ≤
      (P * n + 1) * 2 ^ ((P - 1) * cm) :=
  count_badJ P cm n 1 hP

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.count_digit
#verify_clean FormalRV.Audit.Shared.Runway.count_badJ
#verify_clean FormalRV.Audit.Shared.Runway.count_bad
