import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureSteps

/-!
# Column orthogonality of the parsed readout phase word

This module proves `col_ortho`, the column orthogonality of the parsed readout phase word: summing the
phase difference `ω(P_s(x0) - P_s(x))` over every outcome word `s < 2^w` gives `2^w` on the diagonal and
`0` off it. The top bit of `s` enters only the last stage with weight `2^(g-1)` (`colTm_top`), so it
either doubles the sum over the low bits or cancels it against the Hadamard sign `ω(±2^(g-1)) = -1`
(`col_pair`); `colPh_ortho` runs the induction on the width over the phase word `colPh`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators
open HoareQftMeasureState (Inst ω bitN ω_add ω_zero ω_period ω_half testBit_add_top
  testBit_top testBit_low_top)

/-- the per-stage phase word of outcome `s` at stage `i` (the parsed `term`, on `g` and `s`) -/
def colTm (g s i : Nat) : Nat :=
  bitN s i * 2 ^ (g - 1) +
    ∑ d ∈ Finset.range (min g (i + 1)), if d = 0 then 0 else bitN s (i - d) * 2 ^ (g - d - 1)

/-- the parsed phase word `P {Q with r := s} 0 x` at width `n` -/
def colPh (g n s x : Nat) : Nat :=
  ∑ i ∈ Finset.range n, bitN x (n - 1 - i) * colTm g s i

theorem colPh_eq_P (Q : Inst) (s x : Nat) :
    HoareQftMeasureState.P { Q with r := s } 0 x = colPh Q.g Q.w s x := by
  unfold HoareQftMeasureState.P colPh colTm HoareQftMeasureState.term HoareQftMeasureState.a
  simp only [Nat.sub_zero, Nat.zero_add]

theorem bitN_lt_two (n i : Nat) : bitN n i < 2 := by
  unfold bitN; split_ifs <;> omega

theorem bitN_zero_eq (x : Nat) : bitN x 0 = x % 2 := by
  unfold bitN
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem bitN_div_two (x j : Nat) : bitN (x / 2) j = bitN x (j + 1) := by
  unfold bitN; rw [Nat.testBit_div_two]

/-- `ω(2^(g-1)) = -1` -/
theorem ω_half_pos (Q : Inst) (hg : 1 ≤ Q.g) : ω Q ((2 : ℤ) ^ (Q.g - 1)) = -1 := by
  have hneg : ω Q (-(2 : ℤ) ^ (Q.g - 1)) = -1 := by
    have := ω_half Q hg
    push_cast at this
    exact this
  have h2 : (2 : ℤ) ^ Q.g = 2 * 2 ^ (Q.g - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := ω_period Q (-(2 : ℤ) ^ (Q.g - 1)) 1
  rw [h2, show -(2 : ℤ) ^ (Q.g - 1) + 2 * 2 ^ (Q.g - 1) * 1 = 2 ^ (Q.g - 1) by ring] at this
  rw [this, hneg]

/-- `ω(-2^(g-1)) = -1` -/
theorem ω_half_neg (Q : Inst) (hg : 1 ≤ Q.g) : ω Q (-(2 : ℤ) ^ (Q.g - 1)) = -1 := by
  have := ω_half Q hg
  push_cast at this
  exact this

/-- peeling the last stage: it reads bit `0` of `x`, the others read `x / 2` -/
theorem colPh_succ (g n s x : Nat) :
    colPh g (n + 1) s x = colPh g n s (x / 2) + bitN x 0 * colTm g s n := by
  unfold colPh
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [bitN_div_two, show n - 1 - i + 1 = n + 1 - 1 - i by omega]
  · rw [show n + 1 - 1 - n = 0 by omega]

/-- stage `i < n` reads only bits of `s` below `n` -/
theorem colTm_low (g n s i : Nat) (hs : s < 2 ^ n) (hi : i < n) :
    colTm g (2 ^ n + s) i = colTm g s i := by
  have hb : ∀ j, j < n → bitN (2 ^ n + s) j = bitN s j := fun j hj ↦ by
    unfold bitN; rw [testBit_add_top _ _ _ hs hj]
  unfold colTm
  rw [hb i hi]
  congr 1
  refine Finset.sum_congr rfl (fun d hd ↦ ?_)
  rw [Finset.mem_range] at hd
  split_ifs
  · rfl
  · rw [hb _ (by omega)]

/-- stage `n` sees the top bit of `s` with weight `2^(g-1)` -/
theorem colTm_top (g n s : Nat) (hs : s < 2 ^ n) :
    colTm g (2 ^ n + s) n = 2 ^ (g - 1) + colTm g s n := by
  have hb : ∀ j, j < n → bitN (2 ^ n + s) j = bitN s j := fun j hj ↦ by
    unfold bitN; rw [testBit_add_top _ _ _ hs hj]
  have h1 : bitN (2 ^ n + s) n = 1 := by unfold bitN; rw [testBit_top _ _ hs]; simp
  have h0 : bitN s n = 0 := by unfold bitN; rw [testBit_low_top _ _ hs]; simp
  unfold colTm
  rw [h1, h0]
  have hsum : (∑ d ∈ Finset.range (min g (n + 1)),
      if d = 0 then 0 else bitN (2 ^ n + s) (n - d) * 2 ^ (g - d - 1)) =
      ∑ d ∈ Finset.range (min g (n + 1)),
        if d = 0 then 0 else bitN s (n - d) * 2 ^ (g - d - 1) := by
    refine Finset.sum_congr rfl (fun d hd ↦ ?_)
    rw [Finset.mem_range] at hd
    split_ifs with hd0
    · rfl
    · rw [hb _ (by omega)]
  rw [hsum]
  ring

theorem colPh_low (g n s y : Nat) (hs : s < 2 ^ n) :
    colPh g n (2 ^ n + s) y = colPh g n s y := by
  unfold colPh
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [colTm_low g n s i hs hi]

/-- the two halves of one low outcome: doubled when the stage-`0` bits agree, cancelled
otherwise -/
theorem col_pair (Q : Inst) (hg : 1 ≤ Q.g) (A0 A1 T : ℤ) (b0 b1 : Nat)
    (h0 : b0 < 2) (h1 : b1 < 2) :
    ω Q (A0 + (b0 : ℤ) * T - (A1 + (b1 : ℤ) * T)) +
      ω Q (A0 + (b0 : ℤ) * (2 ^ (Q.g - 1) + T) - (A1 + (b1 : ℤ) * (2 ^ (Q.g - 1) + T))) =
      if b0 = b1 then 2 * ω Q (A0 - A1) else 0 := by
  have hp := ω_half_pos Q hg
  have hn := ω_half_neg Q hg
  rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl <;>
    rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl
  · simp only [ite_true, Nat.cast_zero, zero_mul, add_zero]
    ring
  · simp only [show (0 : Nat) ≠ 1 by omega, ite_false, Nat.cast_zero, Nat.cast_one, zero_mul,
      add_zero, one_mul]
    rw [show A0 - (A1 + (2 ^ (Q.g - 1) + T)) = A0 - (A1 + T) + -(2 : ℤ) ^ (Q.g - 1) by ring,
      ω_add, hn]
    ring
  · simp only [show (1 : Nat) ≠ 0 by omega, ite_false, Nat.cast_zero, Nat.cast_one, zero_mul,
      add_zero, one_mul]
    rw [show A0 + (2 ^ (Q.g - 1) + T) - A1 = A0 + T - A1 + (2 : ℤ) ^ (Q.g - 1) by ring,
      ω_add, hp]
    ring
  · simp only [ite_true, Nat.cast_one, one_mul]
    rw [show A0 + T - (A1 + T) = A0 - A1 by ring,
      show A0 + (2 ^ (Q.g - 1) + T) - (A1 + (2 ^ (Q.g - 1) + T)) = A0 - A1 by ring]
    ring

/-- column orthogonality on `colPh`, by induction on the width -/
theorem colPh_ortho (Q : Inst) (hg : 1 ≤ Q.g) : ∀ n x0 x, x0 < 2 ^ n → x < 2 ^ n →
    ∑ s ∈ Finset.range (2 ^ n), ω Q ((colPh Q.g n s x0 : ℤ) - (colPh Q.g n s x : ℤ)) =
      if x0 = x then ((2 : ℂ) ^ n) else 0 := by
  intro n
  induction n with
  | zero =>
    intro x0 x h0 h1
    have e0 : x0 = 0 := by simp at h0; omega
    have e1 : x = 0 := by simp at h1; omega
    subst e0 e1
    simp [colPh, ω_zero]
  | succ n ih =>
    intro x0 x h0 h1
    have h0' : x0 < 2 ^ n * 2 := by rwa [pow_succ] at h0
    have h1' : x < 2 ^ n * 2 := by rwa [pow_succ] at h1
    have hpair : ∀ s ∈ Finset.range (2 ^ n),
        ω Q ((colPh Q.g (n + 1) s x0 : ℤ) - (colPh Q.g (n + 1) s x : ℤ)) +
          ω Q ((colPh Q.g (n + 1) (2 ^ n + s) x0 : ℤ) -
            (colPh Q.g (n + 1) (2 ^ n + s) x : ℤ)) =
        if bitN x0 0 = bitN x 0 then
          2 * ω Q ((colPh Q.g n s (x0 / 2) : ℤ) - (colPh Q.g n s (x / 2) : ℤ)) else 0 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [colPh_succ, colPh_succ, colPh_succ Q.g n (2 ^ n + s) x0,
        colPh_succ Q.g n (2 ^ n + s) x, colPh_low _ _ _ _ hs, colPh_low _ _ _ _ hs,
        colTm_top _ _ _ hs]
      push_cast
      exact col_pair Q hg _ _ _ _ _ (bitN_lt_two _ _) (bitN_lt_two _ _)
    rw [show (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl hpair]
    by_cases hb : bitN x0 0 = bitN x 0
    · simp only [hb, ite_true]
      rw [← Finset.mul_sum, ih (x0 / 2) (x / 2) (by omega) (by omega)]
      rw [bitN_zero_eq, bitN_zero_eq] at hb
      by_cases hx : x0 = x
      · subst hx
        simp only [ite_true]
        ring
      · have hx2 : x0 / 2 ≠ x / 2 := by omega
        simp only [hx, hx2, ite_false, mul_zero]
    · simp only [hb, ite_false, Finset.sum_const_zero]
      have hx : x0 ≠ x := by rintro rfl; exact hb rfl
      simp only [hx, ite_false]

/-- column orthogonality of the parsed readout phase word over the outcome words -/
theorem col_ortho (Q : HoareQftMeasureState.Inst) (hg : 1 ≤ Q.g) (x0 x : Nat)
    (hx0 : x0 < 2 ^ Q.w) (hx : x < 2 ^ Q.w) :
    ∑ s ∈ Finset.range (2 ^ Q.w),
      HoareQftMeasureState.ω Q ((HoareQftMeasureState.P { Q with r := s } 0 x0 : ℤ) -
        (HoareQftMeasureState.P { Q with r := s } 0 x : ℤ)) =
      if x0 = x then ((2 : ℂ) ^ Q.w) else 0 := by
  simp only [colPh_eq_P]
  exact colPh_ortho Q hg Q.w x0 x hx0 hx

#verify_clean col_ortho

end FormalRV.Audit.Gidney2025.TopFramed
