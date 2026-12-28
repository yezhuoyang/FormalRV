import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldOne
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords

/-!
# The fold and unfold loops over the runways, as word maps

This module proves the word arithmetic of `geFoldRunways` and `geUnfoldRunways` from their
per-runway rows. Fold `p` reads piece `p`'s runway and piece `p + 1`'s low band and writes that low
band and carry cell `p`, with the shared lookup-output area as scratch (geometry `RwGeom`). Distinct
runways touch distinct cells (`fold_cells`), so a loop is the composition of the per-runway rows
trip by trip (`PairAction.rangeSeq`, `PairAction.rangeSeqDown`, `fold_step`); `unfold_fold` shows
the per-runway unfold undoes the per-runway fold on clean cells.
-/

set_option autoImplicit false

/-! ## `geFoldRunways` and `geUnfoldRunways` from their per-runway rows only

Fold `p` reads piece `p`'s runway and piece `p + 1`'s low band, writes that low band and carry
cell `p` after the pieces, with the shared lookup-output area as its scratch. Distinct runways
touch distinct cells, so the loop is the composition of the per-runway rows, trip by trip. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

/-- a loop whose `k`-th cell maps the word after `k` trips to the word after `k + 1` -/
theorem PairAction.rangeSeq {dim : Nat} (cell : Nat → BaseCom dim) (Fk : Nat → Nat → Nat) :
    ∀ n, (∀ k, k < n → PairAction (cell k) (Fk k) (fun z ↦ word dim (Fk (k + 1) z))) →
      PairAction ((List.range n).foldl (fun a k ↦ Com.useq a (cell k)) Com.cskip) (Fk 0)
        (fun z ↦ word dim (Fk n z))
  | 0, _ => fun _ _ _ _ ↦ rfl
  | n + 1, h => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (PairAction.rangeSeq cell Fk n (fun k hk ↦ h k (by omega))).then (h n (by omega))

/-! ### Words -/

/-- the register's carry cells and the fold scratch at `ob` cleared -/
def clrFoldN (G L P R ob z : Nat) : Nat := setRegN (setRegN z (R + P * L) P 0) ob (L - G + 2) 0

/-- the geometry of a runway register: pieces of `L = G + cm` wires, `0 < cm < G`, one carry
cell per piece, and the fold scratch after the register -/
structure RwGeom (dim P G L R ob : Nat) : Prop where
  hG : 0 < G
  hGL : G < L
  hL2 : L < 2 * G
  hro : R + P * (L + 1) ≤ ob
  hfit : ob + (L - G) + 2 ≤ dim

/-- a band no fold before `k` writes keeps its value -/
theorem rwFoldN_off {G L R P b n : Nat} (z : Nat) :
    ∀ k, (∀ j, j < k → (b + n ≤ R + (j + 1) * L ∨ R + (j + 1) * L + (L - G) ≤ b) ∧
      (b + n ≤ R + P * L + j ∨ R + P * L + j + 1 ≤ b)) →
      getRegN (rwFoldN G L R P k z) b n = getRegN z b n := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have hk := h k (by omega)
    rw [rwFoldN, getRegN_setRegN_off (by rcases hk.2 with h2 | h2 <;> omega),
      getRegN_setRegN_off (by rcases hk.1 with h1 | h1 <;> omega),
      ih (fun j hj ↦ h j (by omega))]

/-- the `k`-th fold's cells are untouched by the earlier folds -/
theorem fold_cells {dim P G L R ob : Nat} (Gm : RwGeom dim P G L R ob) {k : Nat}
    (hk : k + 1 < P) (z : Nat) :
    let w := rwFoldN G L R P k z
    getRegN w (R + (k + 1) * L) (L - G) = getRegN z (R + (k + 1) * L) (L - G) ∧
      getRegN w (R + k * L + G) (L - G) = getRegN z (R + k * L + G) (L - G) ∧
      getRegN w (R + P * L + k) 1 = getRegN z (R + P * L + k) 1 ∧
      getRegN w ob (L - G + 2) = getRegN z ob (L - G + 2) := by
  intro w
  have hG := Gm.hG; have hGL := Gm.hGL; have hL2 := Gm.hL2; have hro := Gm.hro
  have hPL : (k + 1) * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show k + 2 ≤ P by omega)
    rw [show (k + 2) * L = (k + 1) * L + L by ring] at this; exact this
  have hkL : k * L + L = (k + 1) * L := by ring
  have hP1 : P * (L + 1) = P * L + P := by ring
  refine ⟨rwFoldN_off z k (fun j hj ↦ ⟨?_, ?_⟩), rwFoldN_off z k (fun j hj ↦ ⟨?_, ?_⟩),
    rwFoldN_off z k (fun j hj ↦ ⟨?_, ?_⟩), rwFoldN_off z k (fun j hj ↦ ⟨?_, ?_⟩)⟩
  · have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right _ (by omega)
    right; omega
  · left; omega
  · have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right _ (by omega)
    right; omega
  · left; omega
  · have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right _ (by omega)
    right; omega
  · right; omega
  · have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right _ (by omega)
    right; omega
  · right; omega

/-- a descending loop whose cell `k` maps the word `Fd (k + 1)` to `Fd k` -/
theorem PairAction.rangeSeqDown {dim : Nat} (cell : Nat → BaseCom dim) (Fd : Nat → Nat → Nat)
    (inp : Nat → Nat) :
    ∀ n (seed : BaseCom dim), PairAction seed inp (fun z ↦ word dim (Fd n z)) →
      (∀ k, k < n → PairAction (cell k) (Fd (k + 1)) (fun z ↦ word dim (Fd k z))) →
      PairAction ((List.range n).reverse.foldl (fun a k ↦ Com.useq a (cell k)) seed) inp
        (fun z ↦ word dim (Fd 0 z))
  | 0, _, hs, _ => hs
  | n + 1, seed, hs, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    exact PairAction.rangeSeqDown cell Fd inp n _ (hs.then (h n (by omega)))
      (fun k hk ↦ h k (by omega))

/-- the `p`-th fold's cells, as the per-runway row's parameters -/
theorem fold_geom_at {dim P G L R ob p : Nat} (Gm : RwGeom dim P G L R ob) (hp : p + 1 < P) :
    FoldGeom dim (L - G) (R + p * L + G) (R + (p + 1) * L) (R + P * L + p) ob := by
  have hG := Gm.hG; have hGL := Gm.hGL; have hL2 := Gm.hL2; have hfit := Gm.hfit
  have hro := Gm.hro
  have hPL : (p + 1) * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show p + 2 ≤ P by omega)
    rw [show (p + 2) * L = (p + 1) * L + L by ring] at this; exact this
  have hpL : p * L + L = (p + 1) * L := by ring
  have hP1 : P * (L + 1) = P * L + P := by ring
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- the first `p + 1` folds are the `p`-th per-runway fold after the first `p` -/
theorem fold_step {dim P G L R ob p : Nat} (Gm : RwGeom dim P G L R ob) (hp : p + 1 < P)
    (w : Nat) (hw1 : getRegN w (R + P * L + p) 1 = 0) (hw2 : getRegN w ob (L - G + 2) = 0) :
    foldZ0N (L - G) (R + P * L + p) ob (rwFoldN G L R P p w) = rwFoldN G L R P p w ∧
      foldOutN (L - G) (R + p * L + G) (R + (p + 1) * L) (R + P * L + p) ob
        (rwFoldN G L R P p w) = rwFoldN G L R P (p + 1) w := by
  obtain ⟨h1, h2, h3, h4⟩ := fold_cells Gm hp w
  rw [hw1] at h3
  rw [hw2] at h4
  have hz : foldZ0N (L - G) (R + P * L + p) ob (rwFoldN G L R P p w) = rwFoldN G L R P p w := by
    have i1 : setRegN (rwFoldN G L R P p w) (R + P * L + p) 1 0 = rwFoldN G L R P p w :=
      setRegN_eq_self (by rw [h3, Nat.zero_mod])
    have i2 : setRegN (rwFoldN G L R P p w) ob (L - G + 2) 0 = rwFoldN G L R P p w :=
      setRegN_eq_self (by rw [h4, Nat.zero_mod])
    unfold foldZ0N
    rw [i1, i2]
  refine ⟨hz, ?_⟩
  unfold foldOutN
  rw [hz, h1, h2]
  rfl

/-- the per-runway unfold undoes the per-runway fold on clean cells -/
theorem unfold_fold {dim cm rB acc zP add : Nat} (G : FoldGeom dim cm rB acc zP add) (x : Nat)
    (hx : foldZ0N cm zP add x = x) :
    unfoldOutN cm rB acc zP add (foldOutN cm rB acc zP add x) = x := by
  have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
  set l := getRegN x acc cm with hl
  set r := getRegN x rB cm with hr
  set S := l + r with hS
  have hl_lt : l < 2 ^ cm := getRegN_lt _ _ _
  have hr_lt : r < 2 ^ cm := getRegN_lt _ _ _
  have hS2 : S < 2 ^ (cm + 1) := by rw [pow_succ]; omega
  have hc2 : S >>> cm < 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hS2)
  set y := foldOutN cm rB acc zP add x with hy
  have ey : y = setRegN (setRegN x acc cm (S % 2 ^ cm)) zP 1 (S >>> cm) := by
    rw [hy, foldOutN, hx]
  have yl : getRegN y acc cm = S % 2 ^ cm := by
    rw [ey, getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_same, Nat.mod_mod]
  have yr : getRegN y rB cm = r := by
    rw [ey, getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_off (Or.inl hra)]
  have yc : bitN y zP = S >>> cm := by
    rw [ey, bitN_setRegN_at, Nat.mod_eq_of_lt hc2]
  have hd : unfoldDN cm rB acc zP y = l := by
    unfold unfoldDN
    rw [yl, yc, yr]
    have hsplit : S % 2 ^ cm + 2 ^ cm * (S >>> cm) = S := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.mod_add_div S (2 ^ cm)
    rw [hsplit, show S + 2 ^ (cm + 1) * r - r = l + 2 ^ (cm + 1) * r by
      have : r ≤ 2 ^ (cm + 1) * r := Nat.le_mul_of_pos_left r (Nat.two_pow_pos _)
      omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  have hxa : setRegN x add (cm + 2) 0 = x := by
    have := congrArg (fun w ↦ getRegN w add (cm + 2)) hx
    simp only [foldZ0N, getRegN_setRegN_same, Nat.zero_mod] at this
    exact setRegN_eq_self (by rw [← this, Nat.zero_mod])
  have hxz : setRegN x zP 1 0 = x := by
    have := congrArg (fun w ↦ getRegN w zP 1) hx
    simp only [foldZ0N, getRegN_setRegN_off (Or.inl (show zP + 1 ≤ add by omega)),
      getRegN_setRegN_same, Nat.zero_mod] at this
    exact setRegN_eq_self (by rw [← this, Nat.zero_mod])
  have xz : x.testBit zP = false := by
    have := congrArg (fun w ↦ Nat.testBit w zP) hxz
    simp only [testBit_setRegN, ite_eq_left (show zP ≤ zP ∧ zP < zP + 1 by omega), Nat.sub_self,
      Nat.zero_testBit] at this
    exact this.symm
  have xa : ∀ q, add ≤ q → q < add + (cm + 2) → x.testBit q = false := fun q h1 h2 ↦ by
    have := congrArg (fun w ↦ Nat.testBit w q) hxa
    simp only [testBit_setRegN, ite_eq_left (show add ≤ q ∧ q < add + (cm + 2) by omega),
      Nat.zero_testBit] at this
    exact this.symm
  unfold unfoldOutN
  rw [hd, Nat.mod_eq_of_lt hl_lt, show l >>> cm = 0 by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hl_lt]
  apply Nat.eq_of_testBit_eq; intro q
  rw [ey]
  simp only [testBit_setRegN]
  by_cases hq1 : zP ≤ q ∧ q < zP + 1
  · rw [ite_eq_left hq1, Nat.zero_testBit, show q = zP by omega, xz]
  rw [ite_eq_right hq1]
  by_cases hq2 : acc ≤ q ∧ q < acc + cm
  · rw [ite_eq_left hq2, hl, testBit_getRegN, decide_eq_true (show q - acc < cm by omega),
      Bool.true_and, show acc + (q - acc) = q by omega]
  rw [ite_eq_right hq2]
  by_cases hq3 : add ≤ q ∧ q < add + (cm + 2)
  · rw [ite_eq_left hq3, Nat.zero_testBit, xa q hq3.1 hq3.2]
  rw [ite_eq_right hq3, ite_eq_right hq1, ite_eq_right hq2]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.PairAction.rangeSeq
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.PairAction.rangeSeqDown
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.unfold_fold
