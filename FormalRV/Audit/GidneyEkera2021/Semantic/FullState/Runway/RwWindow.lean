import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwVirtual
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.CopyFoldedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwWindow

/-!
# A window of the folded register is the source define's window

`geCopyFoldedWindow` reads window `k` of the folded register at `R` in the full state, while the
source define `rwPassSum` indexes its table by window `k` of `vwWord` of the register's pieces. This
module proves that the two agree (`vwWindow_fold`), through the shift of the fold to offset `0`
(`fold_shift`) and the fold's dependence on the pieces alone (`fold_agree`, `vwPos_cases`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwWindow`.
-/

set_option autoImplicit false

/-! ## A window read from the folded register is the source define's window

`geCopyFoldedWindow` reads window `k` of the folded register at `R` in the full state; the source
define `rwPassSum` indexes its table by window `k` of `vwWord` of the register's pieces. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

theorem bitN_high {z n k : Nat} (hz : z < 2 ^ n) (hk : n ≤ k) : bitN z k = 0 := by
  unfold bitN
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hk))]
  rfl

theorem vwPos_off (P G L R v : Nat) : vwPosN P G L R v = R + vwPosN P G L 0 v := by
  unfold vwPosN; split_ifs <;> omega

theorem fSum_shift (G L R z p : Nat) : fSumN G L R z p = fSumN G L 0 (z >>> R) p := by
  simp only [fSumN, getRegN, Nat.zero_add, Nat.shiftRight_add, Nat.add_assoc]

/-- the fold at `R` is the fold at `0` of the state shifted down by `R` -/
theorem fold_shift (G L R P z j : Nat) : ∀ n,
    (rwFoldN G L R P n z).testBit (R + j) = (rwFoldN G L 0 P n (z >>> R)).testBit j
  | 0 => by simp [rwFoldN, Nat.testBit_shiftRight]
  | n + 1 => by
    rw [rwFoldN, rwFoldN, testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN,
      fold_shift G L R P z j n, fSum_shift G L R z n]
    simp only [Nat.zero_add]
    split_ifs <;> first | rfl | (congr 1 <;> omega)

/-- two states agreeing on the pieces fold alike, on the pieces and on the written carries -/
theorem fold_agree {G L P x x' : Nat} (hx : ∀ i < P * L, x.testBit i = x'.testBit i) :
    ∀ n, n + 1 ≤ P → ∀ j, (j < P * L ∨ ∃ p < n, j = P * L + p) →
      (rwFoldN G L 0 P n x).testBit j = (rwFoldN G L 0 P n x').testBit j := by
  intro n
  induction n with
  | zero =>
    intro _ j hj
    rcases hj with hj | ⟨p, hp, _⟩
    · exact hx j hj
    · omega
  | succ n ih =>
    intro hn j hj
    have e1 : (n + 2) * L ≤ P * L := Nat.mul_le_mul_right L (by omega)
    have e2 : (n + 2) * L = (n + 1) * L + L := by ring
    have e3 : (n + 1) * L = n * L + L := by ring
    have hs : fSumN G L 0 x n = fSumN G L 0 x' n := by
      unfold fSumN
      congr 1 <;> apply getRegN_congr <;> intro i hi <;> apply hx <;> omega
    rw [rwFoldN, rwFoldN, testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN, hs]
    split_ifs with h1 h2 <;> try rfl
    apply ih (by omega) j
    rcases hj with hj | ⟨p, hp, rfl⟩
    · exact Or.inl hj
    · refine Or.inr ⟨p, ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · exact hp
      · omega

/-- the wires of the virtual bits: the pieces, and the written carries -/
theorem vwPos_cases {P G L v : Nat} (hP : 0 < P) (hGL : G ≤ L) (hv : v < vwWidthN P G L) :
    vwPosN P G L 0 v < P * L ∨ ∃ p < P - 1, vwPosN P G L 0 v = P * L + p := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  unfold vwPosN
  unfold vwWidthN at hv
  simp only [Nat.add_sub_cancel] at hv ⊢
  have eQ : (Q + 1) * L = Q * L + L := by ring
  split_ifs with h1 h2
  · left
    have hG : 0 < G := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have hq : v / G < Q := (Nat.div_lt_iff_lt_mul hG).mpr h1
    have := Nat.mul_le_mul_right L (show v / G + 1 ≤ Q by omega)
    have : (v / G + 1) * L = v / G * L + L := by ring
    have := Nat.mod_lt v hG
    omega
  · left; omega
  · right
    refine ⟨v - Q * G - L, ?_, by omega⟩
    have : Q * (G + 1) = Q * G + Q := by ring
    omega

theorem vwWord_lt (P G L y : Nat) : vwWordN P G L y < 2 ^ vwWidthN P G L := by
  have h := digits_lt (L := 1) (n := vwWidthN P G L)
    (a := fun v ↦ bitN (rwFoldN G L 0 P (P - 1) y) (vwPosN P G L 0 v))
    (fun _ _ ↦ by simpa using bitN_lt_two _ _)
  simp only [Nat.mul_one] at h
  exact h

/-- window `k` of the folded register at `R` is window `k` of the virtual word of its pieces -/
theorem vwWindow_fold {P G L R W k z : Nat} (hP : 0 < P) (hGL : G ≤ L) :
    vwWindowN P G L R W k (rwFoldN G L R P (P - 1) z) =
      (vwWordN P G L (getRegN z R (P * L)) >>> (k * W)) % 2 ^ W := by
  have hx : ∀ j < P * L, (z >>> R).testBit j = (getRegN z R (P * L)).testBit j :=
    fun j hj ↦ by rw [Nat.testBit_shiftRight, testBit_getRegN]; simp [hj]
  show _ = getRegN (vwWordN P G L (getRegN z R (P * L))) (k * W) W
  rw [← sum_bits]
  unfold vwWindowN
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  split_ifs with hv
  · rw [bitN_vwWord hv, vwPos_off P G L R]
    congr 1
    apply bitN_congr
    rw [fold_shift]
    exact fold_agree hx (P - 1) (by omega) _ (vwPos_cases hP hGL hv)
  · rw [bitN_high (vwWord_lt P G L _) (by omega)]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.vwWindow_fold
