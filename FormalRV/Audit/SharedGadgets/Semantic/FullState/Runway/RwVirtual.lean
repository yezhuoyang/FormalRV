import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract

/-!
# The virtual word of a folded register decodes it

Folding adds each runway into the next piece's low wires and keeps its carry apart. This module
defines the virtual weights (`vwWeightN`: a carry at its piece's runway weight) and proves what the
folds leave in each piece (`fold_low`, `fold_carry`, `fold_keep`). Its main result `vw_decode` shows
that the virtual word's bits at the virtual weights sum to the register's decoded integer `decN`,
through the per-piece identity `piece_key`.
-/

set_option autoImplicit false

/-! ## The virtual word of a folded register decodes it

Folding adds each runway into the next piece's low wires, its carry kept apart. Read with the
virtual weights (a carry at its piece's runway weight), the virtual word's bits sum to the
register's decoded integer `Σ piece_p · 2^(p·G)`. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

theorem bitN_eq (z k : Nat) : bitN z k = (z >>> k) % 2 := by
  unfold bitN
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ k) with h | h <;> simp [h]

/-- a register's bits, at their weights, are its value -/
theorem sum_bits (z b n : Nat) :
    ∑ i ∈ Finset.range n, bitN z (b + i) * 2 ^ i = getRegN z b n := by
  have h := digits_mod 1 (z >>> b) n
  simp only [Nat.mul_one, pow_one] at h
  unfold getRegN
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [bitN_eq, Nat.shiftRight_add]

/-- at one piece the virtual word is the register's word -/
theorem vwWordN_one (G L y : Nat) : vwWordN 1 G L y = y % 2 ^ L := by
  unfold vwWordN
  have hw : vwWidthN 1 G L = L := by simp [vwWidthN]
  rw [hw, show rwFoldN G L 0 1 (1 - 1) y = y from rfl]
  rw [Finset.sum_congr rfl (fun v hv ↦ by
    rw [show vwPosN 1 G L 0 v = 0 + v by
      unfold vwPosN; have := Finset.mem_range.mp hv; simp; omega])]
  rw [sum_bits]
  simp [getRegN]

/-- the weight of virtual bit `v`: its own for the mains and the top piece, its runway's for a
carry -/
def vwWeightN (P G L v : Nat) : Nat :=
  if v < (P - 1) * G + L then v else (v - (P - 1) * G - L) * G + L

theorem bitN_vwWord {P G L y v : Nat} (hv : v < vwWidthN P G L) :
    bitN (vwWordN P G L y) v = bitN (rwFoldN G L 0 P (P - 1) y) (vwPosN P G L 0 v) := by
  have h := pcN_digits (L := 1) (n := vwWidthN P G L)
    (a := fun v ↦ bitN (rwFoldN G L 0 P (P - 1) y) (vwPosN P G L 0 v))
    (fun _ _ ↦ by simpa using bitN_lt_two _ _) hv
  simp only [Nat.mul_one] at h
  unfold pcN at h
  simp only [Nat.mul_one, pow_one] at h
  rw [bitN_eq, ← h]
  rfl

/-! ### What the folds leave in each piece -/

section Pieces

variable {P G L y : Nat}

/-- fold `p`'s sum, of the original pattern -/
theorem fSum_zero (p : Nat) :
    fSumN G L 0 y p = getRegN y ((p + 1) * L) (L - G) + getRegN y (p * L + G) (L - G) := by
  unfold fSumN; simp

/-- piece `q ≥ 1`'s low band after all folds: fold `q - 1`'s sum, reduced -/
theorem fold_low {q : Nat} (hq1 : 1 ≤ q) (hq : q + 1 ≤ P) (hGL : G < L) :
    getRegN (rwFoldN G L 0 P (P - 1) y) (q * L) (L - G) =
      fSumN G L 0 y (q - 1) % 2 ^ (L - G) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- the folds after `p` leave the band, fold `p` wrote it
  have hk : ∀ k, p + 1 ≤ k → k ≤ P - 1 →
      getRegN (rwFoldN G L 0 P k y) ((p + 1) * L) (L - G) = fSumN G L 0 y p % 2 ^ (L - G) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      have e1 : (k + 1) * L + (L - G) ≤ P * L := by
        have := Nat.mul_le_mul_right L (show k + 2 ≤ P by omega)
        have : (k + 2) * L = (k + 1) * L + L := by ring
        omega
      have c1 : (p + 1) * L + (L - G) ≤ 0 + P * L + k := by
        have := Nat.mul_le_mul_right L (show p + 1 ≤ k + 1 by omega)
        omega
      rcases Nat.eq_or_lt_of_le hk1 with h | h
      · obtain rfl : p = k := by omega
        rw [rwFoldN, getRegN_setRegN_off (Or.inl c1)]
        simp only [Nat.zero_add]
        rw [getRegN_setRegN_same, Nat.mod_mod]
      · have c2 : (p + 1) * L + (L - G) ≤ 0 + (k + 1) * L := by
          have := Nat.mul_le_mul_right L (show p + 2 ≤ k + 1 by omega)
          have : (p + 2) * L = (p + 1) * L + L := by ring
          omega
        rw [rwFoldN, getRegN_setRegN_off (Or.inl c1), getRegN_setRegN_off (Or.inl c2),
          ih (by omega) (by omega)]
  exact hk (P - 1) (by omega) le_rfl

/-- the carry of fold `p` -/
theorem fold_carry {p : Nat} (hp : p + 1 < P) (hGL : G < L) :
    bitN (rwFoldN G L 0 P (P - 1) y) (P * L + p) =
      fSumN G L 0 y p >>> (L - G) % 2 := by
  have hk : ∀ k, p + 1 ≤ k → k ≤ P - 1 →
      getRegN (rwFoldN G L 0 P k y) (P * L + p) 1 =
        (fSumN G L 0 y p >>> (L - G)) % 2 := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk1 with h | h
      · obtain rfl : p = k := by omega
        rw [rwFoldN]
        simp only [Nat.zero_add]
        rw [getRegN_setRegN_same, pow_one]
      · have c1 : P * L + p + 1 ≤ 0 + P * L + k := by omega
        have c2 : 0 + (k + 1) * L + (L - G) ≤ P * L + p := by
          have := Nat.mul_le_mul_right L (show k + 2 ≤ P by omega)
          have : (k + 2) * L = (k + 1) * L + L := by ring
          omega
        rw [rwFoldN, getRegN_setRegN_off (Or.inl c1), getRegN_setRegN_off (Or.inr c2),
          ih (by omega) (by omega)]
  have h := hk (P - 1) (by omega) le_rfl
  rw [bitN_eq]
  unfold getRegN at h
  rw [pow_one] at h
  exact h

/-- the wires the folds never write keep the pattern's bits -/
theorem fold_keep {j : Nat} (hj : ∀ p, p + 1 < P →
    (j < (p + 1) * L ∨ (p + 1) * L + (L - G) ≤ j) ∧ j ≠ P * L + p) :
    (rwFoldN G L 0 P (P - 1) y).testBit j = y.testBit j := by
  have hk : ∀ k, k ≤ P - 1 → (rwFoldN G L 0 P k y).testBit j = y.testBit j := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hj k (by omega)
      have c1 : ¬(0 + P * L + k ≤ j ∧ j < 0 + P * L + k + 1) := by omega
      have c2 : ¬(0 + (k + 1) * L ≤ j ∧ j < 0 + (k + 1) * L + (L - G)) := by omega
      rw [rwFoldN, testBit_setRegN, ite_eq_right c1, testBit_setRegN, ite_eq_right c2,
        ih (by omega)]
  exact hk (P - 1) le_rfl

end Pieces

/-! ### The decode identity -/

section Decode

variable {P G L y : Nat}

/-- piece `q`'s read width: `G` below the top, `L` for the top -/
def pW (P G L q : Nat) : Nat := if q + 1 < P then G else L

theorem pW_ge (hGL : G < L) (hL2 : L < 2 * G) (q : Nat) : L - G ≤ pW P G L q ∧ pW P G L q ≤ L := by
  unfold pW; split_ifs <;> omega

/-- the folded piece `p + 1`, with fold `p`'s carry at its runway weight, is the pattern's piece
plus piece `p`'s runway digit -/
theorem piece_key {p : Nat} (hp : p + 1 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) :
    getRegN (rwFoldN G L 0 P (P - 1) y) ((p + 1) * L) (pW P G L (p + 1)) +
      2 ^ (L - G) * bitN (rwFoldN G L 0 P (P - 1) y) (P * L + p) =
      getRegN y ((p + 1) * L) (pW P G L (p + 1)) + getRegN y (p * L + G) (L - G) := by
  have hw := pW_ge (P := P) hGL hL2 (p + 1)
  set w := pW P G L (p + 1) with hwd
  have hsplit := fun z ↦ getRegN_split z ((p + 1) * L) (L - G) (w - (L - G))
  rw [show L - G + (w - (L - G)) = w by omega] at hsplit
  have hkeep : getRegN (rwFoldN G L 0 P (P - 1) y) ((p + 1) * L + (L - G)) (w - (L - G)) =
      getRegN y ((p + 1) * L + (L - G)) (w - (L - G)) := by
    apply getRegN_congr
    intro j hj
    apply fold_keep
    intro p' hp'
    have e1 : (p + 2) * L ≤ P * L := Nat.mul_le_mul_right L (by omega)
    have e2 : (p + 2) * L = (p + 1) * L + L := by ring
    rcases Nat.lt_trichotomy p' p with h | h | h
    · have := Nat.mul_le_mul_right L (show p' + 1 ≤ p by omega)
      have : (p' + 1) * L + L = (p' + 2) * L := by ring
      have := Nat.mul_le_mul_right L (show p' + 2 ≤ p + 1 by omega)
      constructor
      · right; omega
      · omega
    · subst h
      constructor
      · right; omega
      · omega
    · have := Nat.mul_le_mul_right L (show p + 2 ≤ p' + 1 by omega)
      constructor
      · left; omega
      · omega
  have hS := fSum_zero (G := G) (L := L) (y := y) p
  have hlow := fold_low (P := P) (G := G) (L := L) (y := y) (q := p + 1) (by omega) (by omega) hGL
  rw [Nat.add_sub_cancel] at hlow
  have hcar := fold_carry (P := P) (G := G) (L := L) (y := y) hp hGL
  set sp := fSumN G L 0 y p with hsp
  have hlt : sp < 2 ^ (L - G + 1) := by
    rw [hS, pow_succ]
    have := getRegN_lt y ((p + 1) * L) (L - G)
    have := getRegN_lt y (p * L + G) (L - G)
    omega
  have hc : sp >>> (L - G) % 2 = sp >>> (L - G) := by
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hlt)
  rw [hsplit, hsplit, hkeep, hlow, hcar, hc, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_add_div sp (2 ^ (L - G))
  rw [hS] at this ⊢
  omega

theorem piece_zero (hGL : G < L) (hL2 : L < 2 * G) :
    getRegN (rwFoldN G L 0 P (P - 1) y) 0 (pW P G L 0) = getRegN y 0 (pW P G L 0) := by
  have hw := pW_ge (P := P) hGL hL2 0
  apply getRegN_congr
  intro j hj
  apply fold_keep
  intro p' hp'
  have := Nat.mul_le_mul_right L (show 1 ≤ p' + 1 by omega)
  refine ⟨Or.inl (by omega), ?_⟩
  have : L ≤ P * L := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem pW_low {q : Nat} (hq : q + 1 < P) : pW P G L q = G := by unfold pW; rw [ite_eq_left hq]

theorem pW_top {q : Nat} (hq : ¬q + 1 < P) : pW P G L q = L := by unfold pW; rw [ite_eq_right hq]

/-- the pieces read at their widths, at their weights -/
def pSum (P G L z : Nat) : Nat :=
  ∑ q ∈ Finset.range P, getRegN z (q * L) (pW P G L q) * 2 ^ (q * G)

/-- the decoded integer: the pieces at their widths, and each lower piece's runway digit -/
theorem decN_pieces {Q : Nat} (hGL : G < L) :
    decN (Q + 1) G L y = pSum (Q + 1) G L y +
      ∑ p ∈ Finset.range Q, getRegN y (p * L + G) (L - G) * 2 ^ ((p + 1) * G) := by
  have hlow : ∀ q ∈ Finset.range Q, pcN L y q * 2 ^ (q * G) =
      getRegN y (q * L) (pW (Q + 1) G L q) * 2 ^ (q * G) +
        getRegN y (q * L + G) (L - G) * 2 ^ ((q + 1) * G) := by
    intro q hq
    have hpw : pW (Q + 1) G L q = G := pW_low (by rw [Finset.mem_range] at hq; omega)
    have h := getRegN_split y (q * L) G (L - G)
    rw [show G + (L - G) = L by omega] at h
    show getRegN y (q * L) L * 2 ^ (q * G) = _
    rw [h, hpw, show (q + 1) * G = q * G + G by ring, pow_add]
    ring
  have htop : pW (Q + 1) G L Q = L := pW_top (by omega)
  unfold decN pSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, htop, Finset.sum_congr rfl hlow,
    Finset.sum_add_distrib]
  show _ + getRegN y (Q * L) L * _ = _
  ring

/-- **the virtual word decodes the register**: its bits at the virtual weights sum to `decN` -/
theorem vw_decode (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) :
    ∑ v ∈ Finset.range (vwWidthN P G L), bitN (vwWordN P G L y) v * 2 ^ (vwWeightN P G L v) =
      decN P G L y := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  have hQ : Q + 1 - 1 = Q := Nat.add_sub_cancel Q 1
  set f := rwFoldN G L 0 (Q + 1) (Q + 1 - 1) y with hf
  have e0 : ∑ v ∈ Finset.range (vwWidthN (Q + 1) G L),
      bitN (vwWordN (Q + 1) G L y) v * 2 ^ (vwWeightN (Q + 1) G L v) =
      ∑ v ∈ Finset.range (vwWidthN (Q + 1) G L),
        bitN f (vwPosN (Q + 1) G L 0 v) * 2 ^ (vwWeightN (Q + 1) G L v) :=
    Finset.sum_congr rfl (fun v hv ↦ by rw [bitN_vwWord (Finset.mem_range.mp hv)])
  have hw : vwWidthN (Q + 1) G L = Q * G + L + Q := by unfold vwWidthN; rw [hQ]; ring
  rw [e0, hw, Finset.sum_range_add, Finset.sum_range_add]
  -- the lower pieces' main bits
  have h1 : ∑ x ∈ Finset.range (Q * G),
      bitN f (vwPosN (Q + 1) G L 0 x) * 2 ^ (vwWeightN (Q + 1) G L x) =
      ∑ q ∈ Finset.range Q, getRegN f (q * L) (pW (Q + 1) G L q) * 2 ^ (q * G) := by
    rw [Nat.mul_comm Q G, ← sum_mixed _ G Q, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q hq ↦ ?_)
    rw [Finset.mem_range] at hq
    have hpw : pW (Q + 1) G L q = G := pW_low (by omega)
    rw [hpw, ← sum_bits, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    have hv : i + G * q < Q * G := by
      have := Nat.mul_le_mul_left G (show q + 1 ≤ Q by omega)
      have : G * (q + 1) = G * q + G := by ring
      rw [Nat.mul_comm Q G]; omega
    have hv' : i + G * q < Q * G + L := by omega
    have hd : (i + G * q) / G = q := by
      rw [Nat.add_mul_div_left i q hG, Nat.div_eq_of_lt hi, Nat.zero_add]
    have hm : (i + G * q) % G = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    unfold vwPosN vwWeightN
    rw [hQ, ite_eq_left hv, ite_eq_left hv', hd, hm, pow_add, Nat.mul_comm G q]
    simp only [Nat.zero_add]
    ring
  -- the top piece
  have h2 : ∑ x ∈ Finset.range L,
      bitN f (vwPosN (Q + 1) G L 0 (Q * G + x)) * 2 ^ (vwWeightN (Q + 1) G L (Q * G + x)) =
      getRegN f (Q * L) L * 2 ^ (Q * G) := by
    rw [← sum_bits, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [Finset.mem_range] at hx
    have c1 : ¬Q * G + x < Q * G := by omega
    have c2 : Q * G + x < Q * G + L := by omega
    unfold vwPosN vwWeightN
    rw [hQ, ite_eq_right c1, ite_eq_left c2, ite_eq_left c2, show 0 + Q * L + (Q * G + x) - Q * G =
      Q * L + x by
      omega, pow_add]
    ring
  -- the carries, at their runways' weights
  have h3 : ∑ x ∈ Finset.range Q, bitN f (vwPosN (Q + 1) G L 0 (Q * G + L + x)) *
        2 ^ (vwWeightN (Q + 1) G L (Q * G + L + x)) =
      ∑ p ∈ Finset.range Q,
        2 ^ ((p + 1) * G) * (2 ^ (L - G) * bitN f ((Q + 1) * L + p)) := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have c1 : ¬Q * G + L + x < Q * G := by omega
    have c2 : ¬Q * G + L + x < Q * G + L := by omega
    have e1 : (x + 1) * G = x * G + G := by ring
    unfold vwPosN vwWeightN
    rw [hQ, ite_eq_right c1, ite_eq_right c2, ite_eq_right c2, show Q * G + L + x - Q * G - L =
      x by omega, show x * G + L = (x + 1) * G + (L - G) by omega, pow_add]
    simp only [Nat.zero_add]
    ring
  rw [h1, h2, h3, decN_pieces hGL]
  have h4 : ∀ z, pSum (Q + 1) G L z =
      ∑ p ∈ Finset.range Q, getRegN z ((p + 1) * L) (pW (Q + 1) G L (p + 1)) * 2 ^ ((p + 1) * G) +
        getRegN z 0 (pW (Q + 1) G L 0) := by
    intro z
    unfold pSum
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, pow_zero, Nat.mul_one]
  have h5 : ∑ q ∈ Finset.range Q, getRegN f (q * L) (pW (Q + 1) G L q) * 2 ^ (q * G) +
      getRegN f (Q * L) L * 2 ^ (Q * G) = pSum (Q + 1) G L f := by
    unfold pSum
    rw [Finset.sum_range_succ, pW_top (by omega)]
  have hz : getRegN f 0 (pW (Q + 1) G L 0) = getRegN y 0 (pW (Q + 1) G L 0) :=
    piece_zero hGL hL2
  have hsum : ∑ p ∈ Finset.range Q,
      getRegN f ((p + 1) * L) (pW (Q + 1) G L (p + 1)) * 2 ^ ((p + 1) * G) +
      ∑ p ∈ Finset.range Q,
        2 ^ ((p + 1) * G) * (2 ^ (L - G) * bitN f ((Q + 1) * L + p)) =
      ∑ p ∈ Finset.range Q,
        getRegN y ((p + 1) * L) (pW (Q + 1) G L (p + 1)) * 2 ^ ((p + 1) * G) +
      ∑ p ∈ Finset.range Q, getRegN y (p * L + G) (L - G) * 2 ^ ((p + 1) * G) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [Finset.mem_range] at hp
    have e : getRegN f ((p + 1) * L) (pW (Q + 1) G L (p + 1)) +
        2 ^ (L - G) * bitN f ((Q + 1) * L + p) =
        getRegN y ((p + 1) * L) (pW (Q + 1) G L (p + 1)) + getRegN y (p * L + G) (L - G) :=
      piece_key (by omega) hG hGL hL2
    calc _ = (getRegN f ((p + 1) * L) (pW (Q + 1) G L (p + 1)) +
          2 ^ (L - G) * bitN f ((Q + 1) * L + p)) * 2 ^ ((p + 1) * G) := by ring
      _ = _ := by rw [e]; ring
  rw [h5, h4, h4, hz]
  omega

end Decode

end FormalRV.Audit.SharedGadgets.Runway
