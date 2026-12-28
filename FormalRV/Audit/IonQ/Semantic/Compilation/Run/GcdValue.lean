import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdArith

/-!
# The recorded binary GCD computes the division and the multiplication

`GcdParts` gives the record and the two replays as changes of the word (`gcdRecordW`,
`gcdDivPart`, `gcdMulPart`), with no hypothesis on what the registers hold.  This module follows
them as integers: the record is a binary GCD on `u = 2^n − K`, `w = 2x + 2^n − K` that stores
its flags in the registers' top wires, the division replays its steps on the registers `(A, B)`
from `(0, y)`, the multiplication replays them backwards from `(y, y)`.

* `recStep`, `recUW`, `recA`, `recM`, `recFlag`: the record as integers, its flags and the five
  wires each group stores; `c6bits_five`: three valid pairs of flags compress to five wires.
* `RecLay`, `RecFits`, `RecInv`, `recInv_group`, `recInv_groups`, `RecStart`, `recInv_pre`,
  `RecDone`, **`gcdRecordW_done`**: on words, when the integer record fits the widths of its
  steps and ends at `(1, 1)`, the record leaves the stored flags of the integer record and clears
  the registers otherwise.
* `NoWrap`, `gsW_eq`, `RecNoWrap`, `recUW_odd`, `recStep_zmod`: a step that does not wrap takes
  `w` to `(w ∓ u)/2`, both registers stay odd, and modulo an odd modulus `2·w' = w ∓ u`.
* `divAB`, `DivExact`, `ABRel`, `divAB_zmod`, **`divAB_result`**: the division as integers; when
  each step is exact its registers are `c` times the record's, so they end at the value of `c`,
  `c·x = y`.
* `mulAB`, `MulExact`, `mulAB_zmod`, **`mulAB_result`**: the multiplication as integers; it ends
  at `(0, x·y)` modulo `2^n − K`.
* `abW`, `RplLay`, `divStepW_val`, `mulStepW_val`, `flags_fetch`, `divGroup_abW`,
  **`gcdDiv_abW`**, `mulGroup_abW`, **`gcdMul_abW`**: on words the replays only change the two
  registers, to the integer values.

The record's fit, its end at `(1, 1)`, the absence of a wrap and the replays' exactness are the
failure sets of the recorded GCD, which the paper's failure rate bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder
open GEWordContract (setRegN testBit_setRegN)

/-! ## The record as integers -/

/-- A step of the record on the registers `(u, w)` of `D` bits: `w` becomes `gsW`, and the two
are swapped when the second flag is set. -/
def recStep (D T : Nat) (s : Nat × Nat) : Nat × Nat :=
  if gsM D T s.1 s.2 = true then (gsW D s.1 s.2, s.1) else (s.1, gsW D s.1 s.2)

/-- **The record's registers before its step `k`**, from `(u₀, w₀)`. -/
def recUW (n pad tr u0 w0 : Nat) : Nat → Nat × Nat
  | 0 => (u0, w0)
  | k + 1 => recStep (gcdD n pad k) (gcdT n pad tr k) (recUW n pad tr u0 w0 k)

/-- The first flag of the record's step `k`. -/
def recA (n pad tr u0 w0 k : Nat) : Bool :=
  gsA (recUW n pad tr u0 w0 k).1 (recUW n pad tr u0 w0 k).2

/-- The second flag of the record's step `k`. -/
def recM (n pad tr u0 w0 k : Nat) : Bool :=
  gsM (gcdD n pad k) (gcdT n pad tr k) (recUW n pad tr u0 w0 k).1 (recUW n pad tr u0 w0 k).2

/-- The five wires group `j` of the record stores: its six flags compressed. -/
def recFlag (n pad tr u0 w0 j i : Nat) : Bool :=
  c6bits (recA n pad tr u0 w0 (3 * j)) (recM n pad tr u0 w0 (3 * j))
    (recA n pad tr u0 w0 (3 * j + 1)) (recM n pad tr u0 w0 (3 * j + 1))
    (recA n pad tr u0 w0 (3 * j + 2)) (recM n pad tr u0 w0 (3 * j + 2)) i

theorem shrVal_lt (D V : Nat) : shrVal D V < 2 ^ D := by
  unfold shrVal cmplN
  have h1 := Nat.mod_lt V (Nat.two_pow_pos D)
  split_ifs
  · have := Nat.two_pow_pos D; omega
  · rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) h1

theorem gsW_lt (D U W : Nat) : gsW D U W < 2 ^ D := shrVal_lt _ _

theorem recStep_lt {D T : Nat} {s : Nat × Nat} (h : s.1 < 2 ^ D) :
    (recStep D T s).1 < 2 ^ D ∧ (recStep D T s).2 < 2 ^ D := by
  unfold recStep
  split_ifs
  · exact ⟨gsW_lt _ _ _, h⟩
  · exact ⟨h, gsW_lt _ _ _⟩

/-- The second flag is set only under the first. -/
theorem gsM_imp {D T U W : Nat} (h : gsM D T U W = true) : gsA U W = true := by
  unfold gsM at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **The compression of three valid pairs of flags leaves its sixth wire clear.** -/
theorem c6bits_five (x0 x1 x2 x3 x4 x5 : Bool) (h1 : x1 = true → x0 = true)
    (h3 : x3 = true → x2 = true) (h5 : x5 = true → x4 = true) :
    c6bits x0 x1 x2 x3 x4 x5 5 = false := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> simp_all <;> rfl

/-! ## The loop of `CX` pairs -/

theorem pairS_Q {P Q : Nat → Nat} {g : Word} {k : Nat} (hP : ∀ i < k, ∀ i' < k, P i ≠ Q i')
    (hQ : ∀ i < k, ∀ i' < k, Q i = Q i' → i = i') (hPP : ∀ i < k, ∀ i' < k, P i = P i' → i = i') :
    ∀ i < k, pairS P Q g k (Q i) = xor (g (Q i)) (g (P i)) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [pairS, update_neq _ _ _ _ (fun e ↦ hP k (by omega) i hi e.symm)]
    by_cases hik : i = k
    · subst hik; rw [update_eq]
    · rw [update_neq _ _ _ _ (fun e ↦ hik (hQ i hi k (by omega) e)),
        ih (fun a ha b hb ↦ hP a (by omega) b (by omega)) (fun a ha b hb ↦ hQ a (by omega) b
          (by omega)) (fun a ha b hb ↦ hPP a (by omega) b (by omega)) i (by omega)]

theorem pairS_P {P Q : Nat → Nat} {g : Word} {k : Nat} (hP : ∀ i < k, ∀ i' < k, P i ≠ Q i')
    (hPP : ∀ i < k, ∀ i' < k, P i = P i' → i = i') :
    ∀ i < k, pairS P Q g k (P i) = g (Q i) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [pairS]
    by_cases hik : i = k
    · subst hik; rw [update_eq]
    · rw [update_neq _ _ _ _ (fun e ↦ hik (hPP i hi k (by omega) e)),
        update_neq _ _ _ _ (fun e ↦ hP i hi k (by omega) e),
        ih (fun a ha b hb ↦ hP a (by omega) b (by omega)) (fun a ha b hb ↦ hPP a (by omega) b
          (by omega)) i (by omega)]

/-! ## A step on words -/

/-- **A step on a word whose registers hold `u` and `w`**: the flags and the registers of the
integer step written over it. -/
theorem gcdStepW_eq {D T uB wB zA : Nat} {g : Word} {s : Nat × Nat} (hu : s.1 < 2 ^ D)
    (hw : s.2 < 2 ^ D) (hU : ∀ i < D, g (uB + i) = s.1.testBit i)
    (hW : ∀ i < D, g (wB + i) = s.2.testBit i) :
    gcdStepW D T uB wB zA g = gcdWr D uB wB zA (bit2 (gsA s.1 s.2) (gsM D T s.1 s.2))
      (recStep D T s).2 (recStep D T s).1 g := by
  have e1 : regVal uB D g = s.1 := by rw [regVal_eq_mod hU, Nat.mod_eq_of_lt hu]
  have e2 : regVal wB D g = s.2 := by rw [regVal_eq_mod hW, Nat.mod_eq_of_lt hw]
  unfold gcdStepW recStep
  rw [e1, e2]
  split_ifs <;> rfl

theorem gcdWr_u {D uB wB zA Z Wn Un : Nat} {g : Word} {q : Nat} (hq : q < D)
    (hz : uB + q < zA ∨ zA + 2 ≤ uB + q) (hw : uB + q < wB ∨ wB + D ≤ uB + q) :
    gcdWr D uB wB zA Z Wn Un g (uB + q) = Un.testBit q := by
  unfold gcdWr; rw [seg_out hz, seg_out hw, seg_at hq]

theorem gcdWr_w {D uB wB zA Z Wn Un : Nat} {g : Word} {q : Nat} (hq : q < D)
    (hz : wB + q < zA ∨ zA + 2 ≤ wB + q) :
    gcdWr D uB wB zA Z Wn Un g (wB + q) = Wn.testBit q := by
  unfold gcdWr; rw [seg_out hz, seg_at hq]

theorem gcdWr_z {D uB wB zA Z Wn Un : Nat} {g : Word} {i : Nat} (hi : i < 2) :
    gcdWr D uB wB zA Z Wn Un g (zA + i) = Z.testBit i := by
  unfold gcdWr; rw [seg_at hi]

theorem gcdWr_z0 {D uB wB zA Z Wn Un : Nat} {g : Word} :
    gcdWr D uB wB zA Z Wn Un g zA = Z.testBit 0 := gcdWr_z (i := 0) (by omega)

theorem gcdWr_z1 {D uB wB zA Z Wn Un : Nat} {g : Word} :
    gcdWr D uB wB zA Z Wn Un g (zA + 1) = Z.testBit 1 := gcdWr_z (by omega)

theorem gcdD_anti {n pad k k' : Nat} (h : k ≤ k') : gcdD n pad k' ≤ gcdD n pad k := by
  unfold gcdD
  have := Nat.div_le_div_right (c := 1413) (Nat.mul_le_mul_left 1000 h)
  omega

/-- The registers of the record, the six flags apart, and the stored flags above every width
the steps after them use. -/
structure RecLay (n pad M nG uB wB zB : Nat) : Prop where
  uw : uB + M ≤ wB ∨ wB + M ≤ uB
  uz : uB + M ≤ zB ∨ zB + 6 ≤ uB
  wz : wB + M ≤ zB ∨ zB + 6 ≤ wB
  top : n + 2 ≤ M
  fl : ∀ j < nG, gcdD n pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ M

/-- The record's registers fit the width of step `k`. -/
def RecFits (n pad tr u0 w0 k : Nat) : Prop :=
  (recUW n pad tr u0 w0 k).1 < 2 ^ gcdD n pad k ∧ (recUW n pad tr u0 w0 k).2 < 2 ^ gcdD n pad k

/-- **The words of the record after `j` groups**: the registers hold the integer record on
the width of step `3j` and are clear above it but on the stored flags, the stored flags are
the compressed flags of the groups, the six flag wires are clear, the rest is the word the
record started from. -/
def RecInv (n pad tr M uB wB zB u0 w0 : Nat) (g0 : Word) (j : Nat) (g : Word) : Prop :=
  (∀ q < gcdD n pad (3 * j), g (uB + q) = (recUW n pad tr u0 w0 (3 * j)).1.testBit q ∧
      g (wB + q) = (recUW n pad tr u0 w0 (3 * j)).2.testBit q) ∧
    (∀ j' < j, ∀ i < 5, g (flagWire M j' uB wB i) = recFlag n pad tr u0 w0 j' i) ∧
    (∀ q, gcdD n pad (3 * j) ≤ q → q < M →
      (∀ j' < j, ∀ i < 5, flagWire M j' uB wB i ≠ uB + q) → g (uB + q) = false) ∧
    (∀ q, gcdD n pad (3 * j) ≤ q → q < M →
      (∀ j' < j, ∀ i < 5, flagWire M j' uB wB i ≠ wB + q) → g (wB + q) = false) ∧
    (∀ i < 6, g (zB + i) = false) ∧
    (∀ v, (v < uB ∨ uB + M ≤ v) → (v < wB ∨ wB + M ≤ v) → (v < zB ∨ zB + 6 ≤ v) → g v = g0 v)

/-- A stored flag's wire: the top wires of `w` or of `u`, by the parity of its index. -/
theorem flagWire_cases {M j uB wB i : Nat} (h : (5 * j + i) / 2 < M) :
    (flagWire M j uB wB i = wB + (M - 1 - (5 * j + i) / 2) ∧ (5 * j + i) % 2 = 0) ∨
      (flagWire M j uB wB i = uB + (M - 1 - (5 * j + i) / 2) ∧ (5 * j + i) % 2 = 1) := by
  unfold flagWire
  split_ifs with h
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Stored flags of two indices have two wires. -/
theorem flagWire_inj2 {M j j' uB wB i i' : Nat} (hd : uB + M ≤ wB ∨ wB + M ≤ uB)
    (h1 : (5 * j + i) / 2 < M) (h2 : (5 * j' + i') / 2 < M)
    (h : flagWire M j uB wB i = flagWire M j' uB wB i') : 5 * j + i = 5 * j' + i' := by
  rcases flagWire_cases (uB := uB) (wB := wB) h1 with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
    rcases flagWire_cases (uB := uB) (wB := wB) h2 with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;> omega

set_option maxHeartbeats 8000000 in
/-- **A group of the record keeps the invariant**, when the integer record fits the widths of
its three steps and of the step after them. -/
theorem recInv_group {n pad tr M nG uB wB zB u0 w0 : Nat} {g0 : Word}
    (L : RecLay n pad M nG uB wB zB) {j : Nat} (hj : j < nG)
    (hf0 : RecFits n pad tr u0 w0 (3 * j)) (hf1 : RecFits n pad tr u0 w0 (3 * j + 1))
    (hf2 : RecFits n pad tr u0 w0 (3 * j + 2)) (hf3 : RecFits n pad tr u0 w0 (3 * j + 3))
    {g : Word} (hI : RecInv n pad tr M uB wB zB u0 w0 g0 j g) :
    RecInv n pad tr M uB wB zB u0 w0 g0 (j + 1) (gcdGroupW n pad tr M j uB wB zB g) := by
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
  unfold RecInv gcdGroupW
  rw [show 3 * (j + 1) = 3 * j + 3 by ring]
  have uw := L.uw
  have uz := L.uz
  have wz := L.wz
  have hfl := L.fl j hj
  have h01 : gcdD n pad (3 * j + 1) ≤ gcdD n pad (3 * j) := gcdD_anti (by omega)
  have h12 : gcdD n pad (3 * j + 2) ≤ gcdD n pad (3 * j + 1) := gcdD_anti (by omega)
  have h23 : gcdD n pad (3 * j + 3) ≤ gcdD n pad (3 * j + 2) := gcdD_anti (by omega)
  have hD0 : gcdD n pad (3 * j) ≤ M := by have := L.top; unfold gcdD; omega
  generalize hD0d : gcdD n pad (3 * j) = D0 at *
  generalize hD1d : gcdD n pad (3 * j + 1) = D1 at *
  generalize hD2d : gcdD n pad (3 * j + 2) = D2 at *
  generalize hD3d : gcdD n pad (3 * j + 3) = D3 at *
  -- the integer record
  have es1 : recUW n pad tr u0 w0 (3 * j + 1) =
      recStep D0 (gcdT n pad tr (3 * j)) (recUW n pad tr u0 w0 (3 * j)) := by
    rw [← hD0d]; rfl
  have es2 : recUW n pad tr u0 w0 (3 * j + 2) =
      recStep D1 (gcdT n pad tr (3 * j + 1)) (recUW n pad tr u0 w0 (3 * j + 1)) := by
    rw [← hD1d]; rfl
  have es3 : recUW n pad tr u0 w0 (3 * j + 3) =
      recStep D2 (gcdT n pad tr (3 * j + 2)) (recUW n pad tr u0 w0 (3 * j + 2)) := by
    rw [← hD2d]; rfl
  unfold RecFits at hf0 hf1 hf2 hf3
  rw [hD0d] at hf0
  rw [hD1d] at hf1
  rw [hD2d] at hf2
  rw [hD3d] at hf3
  generalize hs0 : recUW n pad tr u0 w0 (3 * j) = s0 at *
  generalize hs1 : recUW n pad tr u0 w0 (3 * j + 1) = s1 at *
  generalize hs2 : recUW n pad tr u0 w0 (3 * j + 2) = s2 at *
  generalize hs3 : recUW n pad tr u0 w0 (3 * j + 3) = s3 at *
  -- the three steps
  have e1 := gcdStepW_eq (T := gcdT n pad tr (3 * j)) (zA := zB) hf0.1 hf0.2
    (fun i hi ↦ (I1 i hi).1) (fun i hi ↦ (I1 i hi).2)
  rw [← es1] at e1
  generalize hg1 : gcdWr D0 uB wB zB (bit2 (gsA s0.1 s0.2) (gsM D0 (gcdT n pad tr (3 * j)) s0.1
    s0.2)) s1.2 s1.1 g = g1 at e1
  have g1u : ∀ q < M, g1 (uB + q) = if q < D0 then s1.1.testBit q else g (uB + q) := by
    intro q hq
    rw [← hg1]
    split_ifs with h
    · exact gcdWr_u h (by omega) (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  have g1w : ∀ q < M, g1 (wB + q) = if q < D0 then s1.2.testBit q else g (wB + q) := by
    intro q hq
    rw [← hg1]
    split_ifs with h
    · exact gcdWr_w h (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  have e2 := gcdStepW_eq (g := g1) (T := gcdT n pad tr (3 * j + 1)) (zA := zB + 2)
    (lt_of_lt_of_le hf1.1 (Nat.pow_le_pow_right (by norm_num) (le_refl _))) hf1.2
    (fun i hi ↦ by rw [g1u i (by omega), ite_eq_left (by omega)])
    (fun i hi ↦ by rw [g1w i (by omega), ite_eq_left (by omega)])
  rw [← es2] at e2
  generalize hg2 : gcdWr D1 uB wB (zB + 2) (bit2 (gsA s1.1 s1.2) (gsM D1 (gcdT n pad tr (3 * j + 1))
    s1.1 s1.2)) s2.2 s2.1 g1 = g2 at e2
  have g2u : ∀ q < M, g2 (uB + q) = if q < D1 then s2.1.testBit q else g1 (uB + q) := by
    intro q hq
    rw [← hg2]
    split_ifs with h
    · exact gcdWr_u h (by omega) (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  have g2w : ∀ q < M, g2 (wB + q) = if q < D1 then s2.2.testBit q else g1 (wB + q) := by
    intro q hq
    rw [← hg2]
    split_ifs with h
    · exact gcdWr_w h (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  have e3 := gcdStepW_eq (g := g2) (T := gcdT n pad tr (3 * j + 2)) (zA := zB + 4) hf2.1 hf2.2
    (fun i hi ↦ by rw [g2u i (by omega), ite_eq_left (by omega)])
    (fun i hi ↦ by rw [g2w i (by omega), ite_eq_left (by omega)])
  rw [← es3] at e3
  generalize hg3 : gcdWr D2 uB wB (zB + 4) (bit2 (gsA s2.1 s2.2) (gsM D2 (gcdT n pad tr (3 * j + 2))
    s2.1 s2.2)) s3.2 s3.1 g2 = g3 at e3
  have g3u : ∀ q < M, g3 (uB + q) = if q < D2 then s3.1.testBit q else g2 (uB + q) := by
    intro q hq
    rw [← hg3]
    split_ifs with h
    · exact gcdWr_u h (by omega) (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  have g3w : ∀ q < M, g3 (wB + q) = if q < D2 then s3.2.testBit q else g2 (wB + q) := by
    intro q hq
    rw [← hg3]
    split_ifs with h
    · exact gcdWr_w h (by omega)
    · exact gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  -- the registers after the three steps
  have FUlo : ∀ q < D3, g3 (uB + q) = s3.1.testBit q := fun q hq ↦ by
    rw [g3u q (by omega), ite_eq_left (by omega)]
  have FWlo : ∀ q < D3, g3 (wB + q) = s3.2.testBit q := fun q hq ↦ by
    rw [g3w q (by omega), ite_eq_left (by omega)]
  have hb : ∀ {x D q : Nat}, x < 2 ^ D → D ≤ q → x.testBit q = false := fun hx hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hq))
  have FUmid : ∀ q, D3 ≤ q → q < D0 → g3 (uB + q) = false := by
    intro q h1 h2
    rw [g3u q (by omega)]
    split_ifs with c2
    · exact hb hf3.1 h1
    · rw [g2u q (by omega)]
      split_ifs with c1
      · exact hb hf2.1 (by omega)
      · rw [g1u q (by omega), ite_eq_left h2]; exact hb hf1.1 (by omega)
  have FWmid : ∀ q, D3 ≤ q → q < D0 → g3 (wB + q) = false := by
    intro q h1 h2
    rw [g3w q (by omega)]
    split_ifs with c2
    · exact hb hf3.2 h1
    · rw [g2w q (by omega)]
      split_ifs with c1
      · exact hb hf2.2 (by omega)
      · rw [g1w q (by omega), ite_eq_left h2]; exact hb hf1.2 (by omega)
  have FUhi : ∀ q, D0 ≤ q → q < M → g3 (uB + q) = g (uB + q) := by
    intro q h1 h2
    rw [g3u q h2, ite_eq_right (by omega), g2u q h2, ite_eq_right (by omega), g1u q h2, ite_eq_right (by omega)]
  have FWhi : ∀ q, D0 ≤ q → q < M → g3 (wB + q) = g (wB + q) := by
    intro q h1 h2
    rw [g3w q h2, ite_eq_right (by omega), g2w q h2, ite_eq_right (by omega), g1w q h2, ite_eq_right (by omega)]
  have Fout : ∀ v, (v < uB ∨ uB + M ≤ v) → (v < wB ∨ wB + M ≤ v) → (v < zB ∨ zB + 6 ≤ v) →
      g3 v = g v := by
    intro v h1 h2 h3
    rw [← hg3, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg2,
      gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg1,
      gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  -- the six flags
  have z12 : ∀ v, (v < zB + 2 ∨ zB + 4 ≤ v) → (v < zB + 4 ∨ zB + 6 ≤ v) → zB ≤ v → v < zB + 6 →
      True := fun _ _ _ _ _ ↦ trivial
  have FZ0 : g3 zB = gsA s0.1 s0.2 := by
    rw [← hg3, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg2,
      gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg1, gcdWr_z0, bit2_0]
  have FZ1 : g3 (zB + 1) = gsM D0 (gcdT n pad tr (3 * j)) s0.1 s0.2 := by
    rw [← hg3, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg2,
      gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg1, gcdWr_z1, bit2_1]
  have FZ2 : g3 (zB + 2) = gsA s1.1 s1.2 := by
    rw [← hg3, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg2, gcdWr_z0,
      bit2_0]
  have FZ3 : g3 (zB + 3) = gsM D1 (gcdT n pad tr (3 * j + 1)) s1.1 s1.2 := by
    rw [← hg3, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), ← hg2,
      show zB + 3 = zB + 2 + 1 by omega, gcdWr_z1, bit2_1]
  have FZ4 : g3 (zB + 4) = gsA s2.1 s2.2 := by
    rw [← hg3, gcdWr_z0, bit2_0]
  have FZ5 : g3 (zB + 5) = gsM D2 (gcdT n pad tr (3 * j + 2)) s2.1 s2.2 := by
    rw [← hg3, show zB + 5 = zB + 4 + 1 by omega, gcdWr_z1, bit2_1]
  have hc6 : c6W zB g3 = seg zB 6 (c6bits (gsA s0.1 s0.2) (gsM D0 (gcdT n pad tr (3 * j)) s0.1
      s0.2) (gsA s1.1 s1.2) (gsM D1 (gcdT n pad tr (3 * j + 1)) s1.1 s1.2) (gsA s2.1 s2.2)
      (gsM D2 (gcdT n pad tr (3 * j + 2)) s2.1 s2.2)) g3 := by
    unfold c6W
    rw [FZ0, FZ1, FZ2, FZ3, FZ4, FZ5]
  have hflag : ∀ i < 5, recFlag n pad tr u0 w0 j i = c6bits (gsA s0.1 s0.2)
      (gsM D0 (gcdT n pad tr (3 * j)) s0.1 s0.2) (gsA s1.1 s1.2)
      (gsM D1 (gcdT n pad tr (3 * j + 1)) s1.1 s1.2) (gsA s2.1 s2.2)
      (gsM D2 (gcdT n pad tr (3 * j + 2)) s2.1 s2.2) i := by
    intro i _
    unfold recFlag recA recM
    rw [hs0, hs1, hs2, hD0d, hD1d, hD2d]
  generalize hc : c6bits (gsA s0.1 s0.2) (gsM D0 (gcdT n pad tr (3 * j)) s0.1 s0.2)
    (gsA s1.1 s1.2) (gsM D1 (gcdT n pad tr (3 * j + 1)) s1.1 s1.2) (gsA s2.1 s2.2)
    (gsM D2 (gcdT n pad tr (3 * j + 2)) s2.1 s2.2) = c at hc6 hflag
  have hc5 : c 5 = false := by
    rw [← hc]
    exact c6bits_five _ _ _ _ _ _ gsM_imp gsM_imp gsM_imp
  -- the stored flags' wires
  have hM : ∀ j' < nG, ∀ i < 5, (5 * j' + i) / 2 < M := fun j' hj' i hi ↦ by
    have := L.fl j' hj'; omega
  have Qpos : ∀ i < 5, ∃ q, D3 ≤ q ∧ q < M ∧
      ((flagWire M j uB wB i = uB + q) ∨ (flagWire M j uB wB i = wB + q)) := by
    intro i hi
    rcases flagWire_cases (uB := uB) (wB := wB) (hM j hj i hi) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨M - 1 - (5 * j + i) / 2, by omega, by omega, Or.inr e⟩
    · exact ⟨M - 1 - (5 * j + i) / 2, by omega, by omega, Or.inl e⟩
  have hPQ : ∀ i < 5, ∀ i' < 5, zB + i ≠ flagWire M j uB wB i' := by
    intro i hi i' hi' e
    obtain ⟨q, h1, h2, h3 | h3⟩ := Qpos i' hi' <;> omega
  have hQQ : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i = flagWire M j uB wB i' → i = i' :=
    fun i hi i' hi' e ↦ by have := flagWire_inj2 uw (hM j hj i hi) (hM j hj i' hi') e; omega
  have hPP : ∀ i < 5, ∀ i' < 5, zB + i = zB + i' → i = i' := fun _ _ _ _ e ↦ by omega
  -- a stored wire of an earlier group
  have Fold : ∀ j' < j, ∀ i < 5, ∃ q, D0 ≤ q ∧ q < M ∧
      ((flagWire M j' uB wB i = uB + q) ∨ (flagWire M j' uB wB i = wB + q)) := by
    intro j' hj' i hi
    have h3 := L.fl j' (by omega)
    have hd : gcdD n pad (3 * j) ≤ gcdD n pad (3 * j' + 3) := gcdD_anti (by omega)
    rw [hD0d] at hd
    rcases flagWire_cases (uB := uB) (wB := wB) (hM j' (by omega) i hi) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨M - 1 - (5 * j' + i) / 2, by omega, by omega, Or.inr e⟩
    · exact ⟨M - 1 - (5 * j' + i) / 2, by omega, by omega, Or.inl e⟩
  -- the wires of group `j` are clear after the steps
  have hQ0 : ∀ i < 5, g3 (flagWire M j uB wB i) = false := by
    intro i hi
    have hne : ∀ j' < j, ∀ i' < 5, flagWire M j' uB wB i' ≠ flagWire M j uB wB i :=
      fun j' hj' i' hi' e ↦ by
        have := flagWire_inj2 uw (hM j' (by omega) i' hi') (hM j hj i hi) e; omega
    obtain ⟨q, h1, h2, h3 | h3⟩ := Qpos i hi
    · rw [h3]
      by_cases hq : q < D0
      · exact FUmid q h1 hq
      · rw [FUhi q (by omega) h2]
        exact I3 q (by omega) h2 (fun j' hj' i' hi' e ↦ hne j' hj' i' hi' (by rw [e, h3]))
    · rw [h3]
      by_cases hq : q < D0
      · exact FWmid q h1 hq
      · rw [FWhi q (by omega) h2]
        exact I4 q (by omega) h2 (fun j' hj' i' hi' e ↦ hne j' hj' i' hi' (by rw [e, h3]))
  rw [e1, e2, e3, hc6]
  unfold storeW
  have G5Q := pairS_Q (g := seg zB 6 c g3) hPQ hQQ hPP
  have G5P := pairS_P (Q := flagWire M j uB wB) (g := seg zB 6 c g3) hPQ hPP
  have G5o : ∀ v, (∀ i < 5, v ≠ zB + i ∧ v ≠ flagWire M j uB wB i) →
      pairS (fun k ↦ zB + k) (flagWire M j uB wB) (seg zB 6 c g3) 5 v = seg zB 6 c g3 v :=
    fun v h ↦ pairS_off _ _ _ 5 h
  refine ⟨fun q hq ↦ ?_, fun j' hj' i hi ↦ ?_, fun q h1 h2 hn ↦ ?_, fun q h1 h2 hn ↦ ?_,
    fun i hi ↦ ?_, fun v h1 h2 h3 ↦ ?_⟩
  · -- the registers below the new width
    have hn : ∀ i < 5, uB + q ≠ zB + i ∧ uB + q ≠ flagWire M j uB wB i ∧
        wB + q ≠ zB + i ∧ wB + q ≠ flagWire M j uB wB i := by
      intro i hi
      obtain ⟨q', h1, h2, h3 | h3⟩ := Qpos i hi <;> refine ⟨by omega, ?_, by omega, ?_⟩ <;>
        rw [h3] <;> omega
    rw [G5o _ (fun i hi ↦ ⟨(hn i hi).1, (hn i hi).2.1⟩),
      G5o _ (fun i hi ↦ ⟨(hn i hi).2.2.1, (hn i hi).2.2.2⟩),
      seg_out (by omega), seg_out (by omega)]
    exact ⟨FUlo q hq, FWlo q hq⟩
  · -- the stored wires
    by_cases hjj : j' = j
    · subst hjj
      rw [G5Q i hi, seg_out (by obtain ⟨q, h1, h2, h3 | h3⟩ := Qpos i hi <;> rw [h3] <;> omega),
        seg_at (by omega), hQ0 i hi, Bool.false_xor, hflag i hi]
    · have hj'' : j' < j := by omega
      have hne : ∀ i' < 5, flagWire M j' uB wB i ≠ zB + i' ∧
          flagWire M j' uB wB i ≠ flagWire M j uB wB i' := by
        intro i' hi'
        refine ⟨?_, fun e ↦ ?_⟩
        · obtain ⟨q, h1, h2, h3 | h3⟩ := Fold j' hj'' i hi <;> rw [h3] <;> omega
        · have := flagWire_inj2 uw (hM j' (by omega) i hi) (hM j hj i' hi') e; omega
      rw [G5o _ hne, seg_out (by obtain ⟨q, h1, h2, h3 | h3⟩ := Fold j' hj'' i hi <;> rw [h3] <;>
        omega)]
      obtain ⟨q, h1, h2, h3 | h3⟩ := Fold j' hj'' i hi
      · rw [h3, FUhi q h1 h2, ← h3]; exact I2 j' hj'' i hi
      · rw [h3, FWhi q h1 h2, ← h3]; exact I2 j' hj'' i hi
  · -- the clear wires of `u`
    have hne : ∀ i < 5, uB + q ≠ zB + i ∧ uB + q ≠ flagWire M j uB wB i :=
      fun i hi ↦ ⟨by omega, fun e ↦ hn j (by omega) i hi e.symm⟩
    rw [G5o _ hne, seg_out (by omega)]
    by_cases hq : q < D0
    · exact FUmid q h1 hq
    · rw [FUhi q (by omega) h2]
      exact I3 q (by omega) h2 (fun j' hj' i hi ↦ hn j' (by omega) i hi)
  · -- the clear wires of `w`
    have hne : ∀ i < 5, wB + q ≠ zB + i ∧ wB + q ≠ flagWire M j uB wB i :=
      fun i hi ↦ ⟨by omega, fun e ↦ hn j (by omega) i hi e.symm⟩
    rw [G5o _ hne, seg_out (by omega)]
    by_cases hq : q < D0
    · exact FWmid q h1 hq
    · rw [FWhi q (by omega) h2]
      exact I4 q (by omega) h2 (fun j' hj' i hi ↦ hn j' (by omega) i hi)
  · -- the six flag wires
    by_cases hi5 : i < 5
    · rw [G5P i hi5, seg_out (by obtain ⟨q, h1, h2, h3 | h3⟩ := Qpos i hi5 <;> rw [h3] <;> omega),
        hQ0 i hi5]
    · have h5 : i = 5 := by omega
      subst h5
      have hne : ∀ i' < 5, zB + 5 ≠ zB + i' ∧ zB + 5 ≠ flagWire M j uB wB i' := by
        intro i' hi'
        refine ⟨by omega, fun e ↦ ?_⟩
        obtain ⟨q, h1, h2, h3 | h3⟩ := Qpos i' hi' <;> rw [h3] at e <;> omega
      rw [G5o _ hne, seg_at (by omega), hc5]
  · -- the rest
    have hne : ∀ i < 5, v ≠ zB + i ∧ v ≠ flagWire M j uB wB i := by
      intro i hi
      refine ⟨by omega, fun e ↦ ?_⟩
      obtain ⟨q, _, h2', h3' | h3'⟩ := Qpos i hi <;> rw [h3'] at e <;> omega
    rw [G5o _ hne, seg_out (by omega), Fout v h1 h2 h3]
    exact I6 v h1 h2 h3

/-- **The groups keep the invariant**, when the integer record fits every width. -/
theorem recInv_groups {n pad tr M nG uB wB zB u0 w0 : Nat} {g0 : Word}
    (L : RecLay n pad M nG uB wB zB) (hfit : ∀ k ≤ 3 * nG, RecFits n pad tr u0 w0 k) {g : Word}
    (hI : RecInv n pad tr M uB wB zB u0 w0 g0 0 g) :
    ∀ j ≤ nG, RecInv n pad tr M uB wB zB u0 w0 g0 j (iterW (gcdGroupsW n pad tr M uB wB zB) j g)
  | 0, _ => hI
  | j + 1, hj => recInv_group L (by omega) (hfit _ (by omega)) (hfit _ (by omega))
      (hfit _ (by omega)) (hfit _ (by omega)) (recInv_groups L hfit hI j (by omega))

/-- The words a record starts from: `u` and the six flags clear, `w` holding `x`. -/
def RecStart (M uB wB zB x : Nat) (g : Word) : Prop :=
  (∀ q < M, g (uB + q) = false) ∧ (∀ q < M, g (wB + q) = x.testBit q) ∧
    ∀ i < 6, g (zB + i) = false

theorem gcdD_zero (n pad : Nat) : gcdD n pad 0 = n + 2 := by unfold gcdD; omega

theorem testBit_two_mul (x q : Nat) :
    (2 * x).testBit q = (decide (1 ≤ q) && x.testBit (q - 1)) := by
  rw [show 2 * x = 2 ^ 1 * x by ring, Nat.testBit_two_pow_mul]

set_option maxHeartbeats 2000000 in
/-- **The preparation of the record**: `u` holds `2^n − K` and `w` holds `2x + 2^n − K`. -/
theorem recInv_pre {n pad tr M nG uB wB zB K x : Nat} (L : RecLay n pad M nG uB wB zB)
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ n) (hx : x < 2 ^ n) {g : Word} (hg : RecStart M uB wB zB x g) :
    RecInv n pad tr M uB wB zB (2 ^ n - K) (2 * x + (2 ^ n - K)) g 0 (gcdPreW n K uB wB g) := by
  obtain ⟨hu, hw, hz⟩ := hg
  have uw := L.uw
  have uz := L.uz
  have wz := L.wz
  have top := L.top
  have hb : ∀ {y D q : Nat}, y < 2 ^ D → D ≤ q → y.testBit q = false := fun hy hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hq))
  have hC : 2 ^ n - K < 2 ^ n := by omega
  -- the constant written into `u`
  generalize hg1 : xorCW uB n (2 ^ n - K) g = g1
  have g1u : ∀ q < M, g1 (uB + q) = (2 ^ n - K).testBit q := by
    intro q hq
    rw [← hg1]
    unfold xorCW
    by_cases h : q < n
    · rw [seg_at h, hu q hq, Bool.false_xor]
    · rw [seg_out (by omega), hu q hq, hb hC (by omega)]
  have g1o : ∀ v, (v < uB ∨ uB + n ≤ v) → g1 v = g v := fun v h ↦ by
    rw [← hg1]; unfold xorCW; rw [seg_out h]
  -- `w` doubled
  generalize hg2 : shlS wB n n g1 = g2
  have e0 : g1 (wB + n) = false := by
    rw [g1o _ (by omega), hw n (by omega), hb hx (le_refl n)]
  have g2w : ∀ q < M, g2 (wB + q) = (2 * x).testBit q := by
    intro q hq
    rw [← hg2, testBit_two_mul]
    unfold shlS
    by_cases h0 : q = 0
    · subst h0
      rw [ite_eq_right (by omega), ite_eq_left (by omega), e0]; rfl
    · by_cases h1 : q ≤ n
      · rw [ite_eq_left (by omega), e0, Bool.false_xor, show wB + q - 1 = wB + (q - 1) by omega,
          g1o _ (by omega), hw (q - 1) (by omega), decide_eq_true (by omega), Bool.true_and]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), g1o _ (by omega), hw q hq, hb hx (by omega),
          hb hx (by omega), Bool.and_false]
  have g2o : ∀ v, (v < wB ∨ wB + n + 1 ≤ v) → g2 v = g1 v := fun v h ↦ by
    rw [← hg2]; unfold shlS; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  -- `u` added into `w`
  have r1 : regVal uB (n + 2) g2 = 2 ^ n - K := by
    rw [regVal_eq_mod (a := 2 ^ n - K) (fun i hi ↦ by rw [g2o _ (by omega), g1u i (by omega)]),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hC (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have r2 : regVal wB (n + 2) g2 = 2 * x := by
    rw [regVal_eq_mod (a := 2 * x) (fun i hi ↦ g2w i (by omega)),
      Nat.mod_eq_of_lt (show 2 * x < 2 ^ (n + 2) by rw [pow_succ, pow_succ]; omega)]
  unfold gcdPreW
  rw [hg1, hg2]
  unfold addW
  rw [r1, r2]
  refine ⟨fun q hq ↦ ?_, fun j' hj' ↦ absurd hj' (by omega), fun q h1 h2 _ ↦ ?_,
    fun q h1 h2 _ ↦ ?_, fun i hi ↦ ?_, fun v h1 h2 h3 ↦ ?_⟩
  · simp only [Nat.mul_zero, gcdD_zero] at hq ⊢
    rw [seg_out (by omega), seg_at hq, g2o _ (by omega), g1u q (by omega), Nat.add_comm]
    exact ⟨rfl, rfl⟩
  · simp only [Nat.mul_zero, gcdD_zero] at h1
    rw [seg_out (by omega), g2o _ (by omega), g1o _ (by omega), hu q h2]
  · simp only [Nat.mul_zero, gcdD_zero] at h1
    rw [seg_out (by omega), g2o _ (by omega), g1o _ (by omega), hw q h2, hb hx (by omega)]
  · rw [seg_out (by omega), g2o _ (by omega), g1o _ (by omega), hz i hi]
  · rw [seg_out (by omega), g2o _ (by omega), g1o _ (by omega)]

/-- **The word a record leaves**: the stored flags, the registers and the six flag wires clear
otherwise, the rest the word it started from. -/
def RecDone (n pad tr M nG uB wB zB u0 w0 : Nat) (g0 : Word) (g : Word) : Prop :=
  (∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i) ∧
    (∀ q < M, (∀ j < nG, ∀ i < 5, flagWire M j uB wB i ≠ uB + q) → g (uB + q) = false) ∧
    (∀ q < M, (∀ j < nG, ∀ i < 5, flagWire M j uB wB i ≠ wB + q) → g (wB + q) = false) ∧
    (∀ i < 6, g (zB + i) = false) ∧
    (∀ v, (v < uB ∨ uB + M ≤ v) → (v < wB ∨ wB + M ≤ v) → (v < zB ∨ zB + 6 ≤ v) → g v = g0 v)

set_option maxHeartbeats 2000000 in
/-- **The record on words**: from a word holding `x`, when the integer record from
`(2^n − K, 2x + 2^n − K)` fits every width and ends at `(1, 1)`, the record leaves the stored
flags of the integer record and clears the registers otherwise. -/
theorem gcdRecordW_done {n pad tr M nG uB wB zB K x : Nat} (L : RecLay n pad M nG uB wB zB)
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ n) (hx : x < 2 ^ n) (hD : 1 ≤ gcdD n pad (3 * nG))
    (hfit : ∀ k ≤ 3 * nG, RecFits n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) k)
    (hend : recUW n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) (3 * nG) = (1, 1))
    {g : Word} (hg : RecStart M uB wB zB x g) :
    RecDone n pad tr M nG uB wB zB (2 ^ n - K) (2 * x + (2 ^ n - K)) g
      (gcdRecordW n pad tr M nG K uB wB zB g) := by
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ :=
    recInv_groups L hfit (recInv_pre (tr := tr) L hK1 hK hx hg) nG (le_refl _)
  rw [hend] at I1
  have uw := L.uw
  have uz := L.uz
  have wz := L.wz
  have hM : ∀ j < nG, ∀ i < 5, (5 * j + i) / 2 < M := fun j hj i hi ↦ by
    have := L.fl j hj; omega
  -- a stored flag is above the last width
  have Fpos : ∀ j < nG, ∀ i < 5, ∃ q, gcdD n pad (3 * nG) ≤ q ∧ q < M ∧
      ((flagWire M j uB wB i = uB + q) ∨ (flagWire M j uB wB i = wB + q)) := by
    intro j hj i hi
    have h3 := L.fl j hj
    have hd : gcdD n pad (3 * nG) ≤ gcdD n pad (3 * j + 3) := gcdD_anti (by omega)
    rcases flagWire_cases (uB := uB) (wB := wB) (hM j hj i hi) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨M - 1 - (5 * j + i) / 2, by omega, by omega, Or.inr e⟩
    · exact ⟨M - 1 - (5 * j + i) / 2, by omega, by omega, Or.inl e⟩
  have hDM : gcdD n pad (3 * nG) ≤ M := by have := L.top; unfold gcdD; omega
  generalize hW : iterW (gcdGroupsW n pad tr M uB wB zB) nG (gcdPreW n K uB wB g) = G at *
  unfold gcdRecordW
  rw [hW]
  unfold flipW
  have hu0 : G uB = true := by have := (I1 0 hD).1; simpa using! this
  have hw0 : G wB = true := by have := (I1 0 hD).2; simpa using! this
  refine ⟨fun j hj i hi ↦ ?_, fun q hq hn ↦ ?_, fun q hq hn ↦ ?_, fun i hi ↦ ?_,
    fun v h1 h2 h3 ↦ ?_⟩
  · obtain ⟨q, h1, h2, h3⟩ := Fpos j hj i hi
    rw [update_neq _ _ _ _ (by rcases h3 with h3 | h3 <;> rw [h3] <;> omega),
      update_neq _ _ _ _ (by rcases h3 with h3 | h3 <;> rw [h3] <;> omega)]
    exact I2 j hj i hi
  · rw [update_neq _ _ _ _ (by omega)]
    by_cases h0 : q = 0
    · subst h0; rw [Nat.add_zero, update_eq, hu0]; rfl
    · rw [update_neq _ _ _ _ (by omega)]
      by_cases hq' : q < gcdD n pad (3 * nG)
      · rw [(I1 q hq').1]; exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      · exact I3 q (by omega) hq hn
  · by_cases h0 : q = 0
    · subst h0; rw [Nat.add_zero, update_eq, update_neq _ _ _ _ (by omega), hw0]; rfl
    · rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
      by_cases hq' : q < gcdD n pad (3 * nG)
      · rw [(I1 q hq').2]; exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      · exact I4 q (by omega) hq hn
  · rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
    exact I5 i hi
  · rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
    exact I6 v h1 h2 h3

/-! ## The record modulo `2^n − K` -/

theorem testBit_one_iff (v : Nat) : v.testBit 1 = decide (v / 2 % 2 = 1) := by
  rw [show (1 : Nat) = 0 + 1 from rfl, Nat.testBit_succ, Nat.testBit_zero]

/-- When a step of the record does not wrap: its subtraction does not borrow and its addition
fits the width. -/
def NoWrap (D U W : Nat) : Prop := if gsA U W = true then U ≤ W else U + W < 2 ^ D

/-- **A step of the record on two odd registers that does not wrap**: `w` becomes `(w ∓ u)/2`,
odd. -/
theorem gsW_eq {D U W : Nat} (hU : U < 2 ^ D) (hW : W < 2 ^ D) (hu : U % 2 = 1) (hw : W % 2 = 1)
    (h : NoWrap D U W) :
    gsW D U W = (if gsA U W = true then W - U else U + W) / 2 ∧ gsW D U W % 2 = 1 := by
  have hD : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0; omega
    · exact h0
  unfold NoWrap at h
  have ha : gsA U W = true ↔ W / 2 % 2 ≠ U / 2 % 2 := by
    unfold gsA; rw [testBit_one_iff, testBit_one_iff]
    by_cases h1 : W / 2 % 2 = 1 <;> by_cases h2 : U / 2 % 2 = 1 <;> simp [h1, h2] <;> omega
  unfold gsW shrVal xorAll cmplN
  by_cases hA : gsA U W = true
  · rw [ite_eq_left hA] at h ⊢
    rw [ite_eq_left hA, Nat.mod_eq_of_lt hW]
    have e1 : U + (2 ^ D - 1 - W) < 2 ^ D := by omega
    rw [ite_eq_left hA, Nat.mod_eq_of_lt e1, show 2 ^ D - 1 - (U + (2 ^ D - 1 - W)) = W - U by omega]
    have hev : (W - U) % 2 = 0 := by omega
    rw [Nat.testBit_zero, ite_eq_right (by simp; omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, pow_one]
    refine ⟨rfl, ?_⟩
    have := ha.mp hA
    omega
  · rw [ite_eq_right hA] at h ⊢
    rw [ite_eq_right hA, ite_eq_right hA]
    have hev : (U + W) % 2 = 0 := by omega
    rw [Nat.testBit_zero, ite_eq_right (by simp; omega), Nat.mod_eq_of_lt h,
      Nat.shiftRight_eq_div_pow, pow_one]
    refine ⟨rfl, ?_⟩
    have : W / 2 % 2 = U / 2 % 2 := by
      by_contra hc; exact hA (ha.mpr hc)
    omega

/-- When the record does not wrap before step `k`: every earlier step does not. -/
def RecNoWrap (n pad tr u0 w0 k : Nat) : Prop :=
  ∀ i < k, NoWrap (gcdD n pad i) (recUW n pad tr u0 w0 i).1 (recUW n pad tr u0 w0 i).2

/-- **The record keeps both registers odd** when it fits and does not wrap. -/
theorem recUW_odd {n pad tr u0 w0 : Nat} (hu : u0 % 2 = 1) (hw : w0 % 2 = 1) :
    ∀ k, (∀ i ≤ k, RecFits n pad tr u0 w0 i) → RecNoWrap n pad tr u0 w0 k →
      (recUW n pad tr u0 w0 k).1 % 2 = 1 ∧ (recUW n pad tr u0 w0 k).2 % 2 = 1
  | 0, _, _ => ⟨hu, hw⟩
  | k + 1, hf, hn => by
      obtain ⟨h1, h2⟩ := recUW_odd hu hw k (fun i hi ↦ hf i (by omega)) (fun i hi ↦ hn i (by omega))
      have e := (gsW_eq (hf k (by omega)).1 (hf k (by omega)).2 h1 h2 (hn k (by omega))).2
      show (recStep _ _ _).1 % 2 = 1 ∧ (recStep _ _ _).2 % 2 = 1
      unfold recStep
      split_ifs
      · exact ⟨e, h1⟩
      · exact ⟨h1, e⟩

/-- **A step of the record modulo an odd modulus**: twice the new `w` is `w ∓ u`. -/
theorem recStep_zmod {N D U W : Nat} (hU : U < 2 ^ D) (hW : W < 2 ^ D) (hu : U % 2 = 1)
    (hw : W % 2 = 1) (h : NoWrap D U W) :
    (gsW D U W : ZMod N) * 2 = W + (if gsA U W = true then -(U : ZMod N) else U) := by
  obtain ⟨e, hodd⟩ := gsW_eq hU hW hu hw h
  unfold NoWrap at h
  have hev : 2 ∣ (if gsA U W = true then W - U else U + W) := by
    split_ifs at h ⊢ <;> omega
  have e2 := congrArg (Nat.cast : ℕ → ZMod N) (Nat.div_mul_cancel hev)
  rw [← e] at e2
  push_cast at e2
  rw [e2]
  split_ifs at h ⊢
  · rw [Nat.cast_sub h]; ring
  · ring

/-- Twice is injective modulo an odd modulus. -/
theorem two_mul_cancel {N : Nat} (hN : N % 2 = 1) {a b : ZMod N} (h : a * 2 = b * 2) : a = b := by
  have h2 : (((N + 1) / 2 : ℕ) : ZMod N) * 2 = 1 := by
    have e := congrArg (Nat.cast : ℕ → ZMod N) (Nat.div_mul_cancel (show 2 ∣ N + 1 by omega))
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at e
    exact_mod_cast e
  calc a = a * 2 * ((N + 1) / 2 : ℕ) := by rw [mul_assoc, mul_comm (2 : ZMod N), h2, mul_one]
    _ = b * 2 * ((N + 1) / 2 : ℕ) := by rw [h]
    _ = b := by rw [mul_assoc, mul_comm (2 : ZMod N), h2, mul_one]

/-! ## The division's replay as integers -/

/-- **The division's registers `(A, B)` before its step `k ≥ 1`**, from `B = y` and the flags
`fa`, `fm` of the record: the first swap under `fm 0`, then each step halves `B ± A` and swaps
under its second flag. -/
def divAB (n kap tau nFix K : Nat) (fa fm : Nat → Bool) (y : Nat) : Nat → Nat × Nat
  | 0 => (0, y)
  | 1 => if fm 0 = true then (y, 0) else (0, y)
  | k + 2 =>
    if fm (k + 1) = true then
      (divAddVal n kap K (fa (k + 1)) (divAB n kap tau nFix K fa fm y (k + 1)).1
        (fixLow n tau (nFix + 1 - (k + 1)) K (fa (k + 1))
          (divAB n kap tau nFix K fa fm y (k + 1)).2),
        (divAB n kap tau nFix K fa fm y (k + 1)).1)
    else ((divAB n kap tau nFix K fa fm y (k + 1)).1,
      divAddVal n kap K (fa (k + 1)) (divAB n kap tau nFix K fa fm y (k + 1)).1
        (fixLow n tau (nFix + 1 - (k + 1)) K (fa (k + 1))
          (divAB n kap tau nFix K fa fm y (k + 1)).2))

/-- When the division's steps before `nS` are exact. -/
def DivExact (n kap tau nFix K : Nat) (fa fm : Nat → Bool) (y nS : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < nS → DivStepExact n kap tau (nFix + 1 - k) K (fa k)
    (divAB n kap tau nFix K fa fm y k).1 (divAB n kap tau nFix K fa fm y k).2

/-- Two registers are `c` times two others modulo `N`, and reduced. -/
def ABRel (N : Nat) (c : ZMod N) (s r : Nat × Nat) : Prop :=
  (s.1 : ZMod N) = c * r.1 ∧ (s.2 : ZMod N) = c * r.2 ∧ s.1 < N ∧ s.2 < N

/-- **The division follows the record times `c`** modulo `2^n − K`: from `u₀ ≡ 0` and
`w₀ ≡ 2x`, with `c·x = y`, before each step `k` its registers are `c` times the record's. -/
theorem divAB_zmod {n kap tau nFix K pad tr u0 w0 x y nS : Nat} {c : ZMod (2 ^ n - K)}
    (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hu0 : u0 % 2 = 1)
    (hw0 : w0 % 2 = 1) (hu0z : (u0 : ZMod (2 ^ n - K)) = 0)
    (hw0z : (w0 : ZMod (2 ^ n - K)) = 2 * x) (hy : y < 2 ^ n - K) (hc : c * x = y)
    (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k) (hnw : RecNoWrap n pad tr u0 w0 nS)
    (h : DivExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    ∀ k, 1 ≤ k → k ≤ nS → ABRel (2 ^ n - K) c
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k)
      (recUW n pad tr u0 w0 k) := by
  have hp : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · -- the first swap
      subst h0
      have hr := recStep_zmod (N := 2 ^ n - K) (hfit 0 (by omega)).1 (hfit 0 (by omega)).2
        hu0 hw0 (hnw 0 (by omega))
      simp only [recUW] at hr
      have hz (c : Prop) [Decidable c] : (if c then -(0 : ZMod (2 ^ n - K)) else 0) = 0 := by
        split_ifs <;> simp
      rw [hu0z, hw0z] at hr
      replace hr := hr.trans (congrArg (HAdd.hAdd (2 * (x : ZMod (2 ^ n - K)))) (hz _))
      rw [add_zero, mul_comm (2 : ZMod (2 ^ n - K))] at hr
      have hx := two_mul_cancel hp hr
      show ABRel _ c
        (if gsM (gcdD n pad 0) (gcdT n pad tr 0) u0 w0 = true then (y, 0) else (0, y))
        (if gsM (gcdD n pad 0) (gcdT n pad tr 0) u0 w0 = true then
          (gsW (gcdD n pad 0) u0 w0, u0) else (u0, gsW (gcdD n pad 0) u0 w0))
      split_ifs
      · exact ⟨by rw [hx, hc], by rw [hu0z, mul_zero, Nat.cast_zero], hy, by omega⟩
      · exact ⟨by rw [hu0z, mul_zero, Nat.cast_zero], by rw [hx, hc], by omega, hy⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) (by omega)
      have hodd := recUW_odd (n := n) (pad := pad) (tr := tr) hu0 hw0 (k' + 1)
        (fun i hi ↦ hfit i (by omega)) (fun i hi ↦ hnw i (by omega))
      have hr := recStep_zmod (N := 2 ^ n - K) (hfit (k' + 1) (by omega)).1
        (hfit (k' + 1) (by omega)).2 hodd.1 hodd.2 (hnw (k' + 1) (by omega))
      obtain ⟨hD, hDl⟩ := divStep_zmod (tau := tau) (fix := nFix + 1 - (k' + 1)) hn hk hKo hK
        (by omega) (h (k' + 1) (by omega) (by omega))
      generalize hs : divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
        (k' + 1) = s at i1 i2 i3 i4 hD hDl
      generalize hrr : recUW n pad tr u0 w0 (k' + 1) = r at i1 i2 i3 i4 hr hodd
      have hDc : (divAddVal n kap K (recA n pad tr u0 w0 (k' + 1)) s.1
          (fixLow n tau (nFix + 1 - (k' + 1)) K (recA n pad tr u0 w0 (k' + 1)) s.2) :
          ZMod (2 ^ n - K)) = c * gsW (gcdD n pad (k' + 1)) r.1 r.2 := by
        apply two_mul_cancel hp
        rw [hD, mul_assoc, hr, i1, i2]
        unfold recA
        rw [hrr]
        split_ifs <;> ring
      show ABRel _ c (if recM n pad tr u0 w0 (k' + 1) = true then _ else _)
        (recStep (gcdD n pad (k' + 1)) (gcdT n pad tr (k' + 1)) (recUW n pad tr u0 w0 (k' + 1)))
      rw [hs, hrr]
      unfold recStep recM
      rw [hrr]
      split_ifs
      · exact ⟨hDc, i1, hDl, i3⟩
      · exact ⟨i1, hDc, i3, hDl⟩

/-! ## The multiplication's replay as integers -/

/-- **The multiplication's registers after it undoes the record's last `d` steps**, from
`(y, y)`: step `nS − 1 − d` is undone by the swap under its second flag, then the doubling with
the operand added or subtracted by its first flag. -/
def mulAB (n kap tau nFix K : Nat) (fa fm : Nat → Bool) (y nS : Nat) : Nat → Nat × Nat
  | 0 => (y, y)
  | d + 1 =>
    (cswapA (fm (nS - 1 - d)) (mulAB n kap tau nFix K fa fm y nS d).1
        (mulAB n kap tau nFix K fa fm y nS d).2,
      mulStepVal n kap tau (nFix + 1 - (nS - 1 - d)) K (fa (nS - 1 - d))
        (cswapA (fm (nS - 1 - d)) (mulAB n kap tau nFix K fa fm y nS d).1
          (mulAB n kap tau nFix K fa fm y nS d).2)
        (if fm (nS - 1 - d) = true then (mulAB n kap tau nFix K fa fm y nS d).1
          else (mulAB n kap tau nFix K fa fm y nS d).2))

/-- When the multiplication's steps are exact. -/
def MulExact (n kap tau nFix K : Nat) (fa fm : Nat → Bool) (y nS : Nat) : Prop :=
  ∀ d, d + 1 < nS → MulStepExact n kap tau (nFix + 1 - (nS - 1 - d)) K (fa (nS - 1 - d))
    (cswapA (fm (nS - 1 - d)) (mulAB n kap tau nFix K fa fm y nS d).1
      (mulAB n kap tau nFix K fa fm y nS d).2)
    (if fm (nS - 1 - d) = true then (mulAB n kap tau nFix K fa fm y nS d).1
      else (mulAB n kap tau nFix K fa fm y nS d).2)

/-- **The multiplication follows the record backwards times `y`** modulo `2^n − K`, as long as
its steps are exact: when the first `D` steps are, after it undoes the last `d ≤ D` steps its
registers are `y` times the record's before step `nS − d`. -/
theorem mulAB_zmod_le {n kap tau nFix K pad tr u0 w0 y nS D : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1)
    (hy : y < 2 ^ n - K) (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k)
    (hnw : RecNoWrap n pad tr u0 w0 nS) (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : ∀ d, d < D → d + 1 < nS → MulStepExact n kap tau (nFix + 1 - (nS - 1 - d)) K
      (recA n pad tr u0 w0 (nS - 1 - d))
      (cswapA (recM n pad tr u0 w0 (nS - 1 - d))
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d).1
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d).2)
      (if recM n pad tr u0 w0 (nS - 1 - d) = true then
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d).1
        else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d).2)) :
    ∀ d, d ≤ D → d < nS → ABRel (2 ^ n - K) (y : ZMod (2 ^ n - K))
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d)
      (recUW n pad tr u0 w0 (nS - d)) := by
  have hp : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  intro d hdD hd
  induction d with
  | zero =>
    rw [Nat.sub_zero, hend]
    exact ⟨by simp [mulAB], by simp [mulAB], hy, hy⟩
  | succ d ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) (by omega)
    have hk1 : nS - d = (nS - 1 - d) + 1 := by omega
    rw [hk1] at i1 i2
    have hodd := recUW_odd (n := n) (pad := pad) (tr := tr) hu0 hw0 (nS - 1 - d)
      (fun i hi ↦ hfit i (by omega)) (fun i hi ↦ hnw i (by omega))
    have hr := recStep_zmod (N := 2 ^ n - K) (hfit (nS - 1 - d) (by omega)).1
      (hfit (nS - 1 - d) (by omega)).2 hodd.1 hodd.2 (hnw (nS - 1 - d) (by omega))
    obtain ⟨hM, hMl⟩ := mulStepVal_zmod hn hk hKo hK (h d (by omega) (by omega))
    rw [show nS - (d + 1) = nS - 1 - d by omega, mulAB]
    generalize hs : mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d =
      s at i1 i2 i3 i4 hM hMl ⊢
    generalize hrr : recUW n pad tr u0 w0 (nS - 1 - d) = r at hr hodd
    simp only [recUW, hrr] at i1 i2
    unfold recStep at i1 i2
    unfold recA recM at hM hMl ⊢
    rw [hrr] at hM hMl ⊢
    unfold cswapA at hM hMl ⊢
    by_cases hm : gsM (gcdD n pad (nS - 1 - d)) (gcdT n pad tr (nS - 1 - d)) r.1 r.2 = true
    · simp only [hm, ite_true] at i1 i2 hM hMl ⊢
      refine ⟨i2, ?_, i4, hMl⟩
      rw [hM, i1, i2]
      apply two_mul_cancel hp
      split_ifs at hr ⊢ <;> linear_combination (2 * (y : ZMod (2 ^ n - K))) * hr
    · simp only [hm, Bool.false_eq_true, ite_false] at i1 i2 hM hMl ⊢
      refine ⟨i1, ?_, i3, hMl⟩
      rw [hM, i1, i2]
      apply two_mul_cancel hp
      split_ifs at hr ⊢ <;> linear_combination (2 * (y : ZMod (2 ^ n - K))) * hr

/-- **The multiplication follows the record backwards times `y`** modulo `2^n − K`: after it
undoes the last `d` steps, its registers are `y` times the record's before step `nS − d`. -/
theorem mulAB_zmod {n kap tau nFix K pad tr u0 w0 y nS : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1)
    (hy : y < 2 ^ n - K) (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k)
    (hnw : RecNoWrap n pad tr u0 w0 nS) (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : MulExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    ∀ d, d < nS → ABRel (2 ^ n - K) (y : ZMod (2 ^ n - K))
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS d)
      (recUW n pad tr u0 w0 (nS - d)) := fun d hd ↦
  mulAB_zmod_le (D := d) hn hk hKo hK hu0 hw0 hy hfit hnw hend (fun d' _ hd' ↦ h d' hd') d
    le_rfl hd

/-! ## The replays on words -/

/-- The word with the operand `A` on `[aB, aB + n)` and the accumulator `B` on
`[bB, bB + n + 1)`. -/
def abW (n aB bB A B : Nat) (g : Word) : Word := seg bB (n + 1) B.testBit (seg aB n A.testBit g)

theorem abW_abW {n aB bB A B A' B' : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    abW n aB bB A' B' (abW n aB bB A B g) = abW n aB bB A' B' g := by
  unfold abW
  rw [seg_comm (b := aB) (n := n) (b' := bB) (n' := n + 1) d, seg_idem, seg_idem]

theorem abW_A {n aB bB A B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) {i : Nat}
    (hi : i < n) : abW n aB bB A B g (aB + i) = A.testBit i := by
  unfold abW; rw [seg_out (by omega), seg_at hi]

theorem abW_B {n aB bB A B : Nat} (g : Word) {i : Nat} (hi : i < n + 1) :
    abW n aB bB A B g (bB + i) = B.testBit i := by
  unfold abW; rw [seg_at hi]

theorem abW_off {n aB bB A B : Nat} (g : Word) {v : Nat} (ha : v < aB ∨ aB + n ≤ v)
    (hb : v < bB ∨ bB + (n + 1) ≤ v) : abW n aB bB A B g v = g v := by
  unfold abW; rw [seg_out hb, seg_out ha]

/-- The accumulator after the swap of its low wires, as a value. -/
theorem cswapB_lt {n : Nat} (c : Bool) {A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n) :
    cswapB n c A B = if c = true then A else B := by
  unfold cswapB
  rw [setRegN_low, Nat.div_eq_of_lt hB, Nat.mul_zero, Nat.add_zero]
  split_ifs
  · exact Nat.mod_eq_of_lt hA
  · exact Nat.mod_eq_of_lt hB

/-- **A step of the division on words**: from the operand `A` and the accumulator `B`, with
the flags `a`, `m`, the registers become the step's integer values. -/
theorem divStepW_val {n kap tau fix K aB bB zA zM A B : Nat} {g : Word} (hA : A < 2 ^ n)
    (hB : B < 2 ^ n)
    (hgA : ∀ i < n, g (aB + i) = A.testBit i) (hgB : ∀ i < n + 1, g (bB + i) = B.testBit i)
    (hD : divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B) < 2 ^ n) :
    divStepW n kap tau fix K aB bB zA zM g =
      abW n aB bB
        (if g zM = true then divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B) else A)
        (if g zM = true then A else divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B))
        g := by
  have e1 : regVal aB n g = A := by rw [regVal_eq_mod hgA, Nat.mod_eq_of_lt hA]
  have e2 : regVal bB (n + 1) g = B := by
    rw [regVal_eq_mod hgB, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  unfold divStepW abStepW
  rw [e1, e2]
  beta_reduce
  rw [cswapB_lt _ hA hD]
  unfold abW cswapA
  rfl

/-- **A step of the multiplication on words**: from the operand `A` and the accumulator `B`,
with the flags `a`, `m`, the registers become the step's integer values. -/
theorem mulStepW_val {n kap tau fix K aB bB zA zM A B : Nat} {g : Word}
    (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (hgA : ∀ i < n, g (aB + i) = A.testBit i) (hgB : ∀ i < n + 1, g (bB + i) = B.testBit i) :
    mulStepW n kap tau fix K aB bB zA zM g =
      abW n aB bB (cswapA (g zM) A B)
        (mulStepVal n kap tau fix K (g zA) (cswapA (g zM) A B) (if g zM = true then A else B))
        g := by
  have e1 : regVal aB n g = A := by rw [regVal_eq_mod hgA, Nat.mod_eq_of_lt hA]
  have e2 : regVal bB (n + 1) g = B := by
    rw [regVal_eq_mod hgB, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  unfold mulStepW abStepW
  rw [e1, e2]
  beta_reduce
  rw [cswapB_lt _ hA hB]
  rfl

/-- The operand and the accumulator apart from each other, from the two registers of the
record and from its six flag wires. -/
structure RplLay (n M uB wB zB aB bB : Nat) : Prop where
  ab : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB
  au : aB + n ≤ uB ∨ uB + M ≤ aB
  aw : aB + n ≤ wB ∨ wB + M ≤ aB
  az : aB + n ≤ zB ∨ zB + 6 ≤ aB
  bu : bB + (n + 1) ≤ uB ∨ uB + M ≤ bB
  bw : bB + (n + 1) ≤ wB ∨ wB + M ≤ bB
  bz : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB

theorem divAB_succ {n kap tau nFix K : Nat} {fa fm : Nat → Bool} {y k : Nat} (hk : 1 ≤ k) :
    divAB n kap tau nFix K fa fm y (k + 1) =
      if fm k = true then
        (divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
          (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2),
          (divAB n kap tau nFix K fa fm y k).1)
      else ((divAB n kap tau nFix K fa fm y k).1,
        divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
          (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

/-- **A step of the division on a word holding its registers**, with its flags on the wires:
the registers become the next ones. -/
theorem divStep_abW {n kap tau nFix K aB bB zA zM y k : Nat} {fa fm : Nat → Bool} {g : Word}
    (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) (hk : 1 ≤ k)
    (hb0 : (divAB n kap tau nFix K fa fm y k).1 < 2 ^ n)
    (hb1 : (divAB n kap tau nFix K fa fm y k).2 < 2 ^ n)
    (hb2 : (divAB n kap tau nFix K fa fm y (k + 1)).1 < 2 ^ n)
    (hb3 : (divAB n kap tau nFix K fa fm y (k + 1)).2 < 2 ^ n)
    (ha : g zA = fa k) (hm : g zM = fm k)
    (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) :
    divStepW n kap tau (nFix + 1 - k) K aB bB zA zM
        (abW n aB bB (divAB n kap tau nFix K fa fm y k).1 (divAB n kap tau nFix K fa fm y k).2 g) =
      abW n aB bB (divAB n kap tau nFix K fa fm y (k + 1)).1
        (divAB n kap tau nFix K fa fm y (k + 1)).2 g := by
  have hD : divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
      (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2) < 2 ^ n := by
    rw [divAB_succ hk] at hb2 hb3
    split_ifs at hb2 hb3
    · exact hb2
    · exact hb3
  rw [divStepW_val hb0 hb1 (fun i hi ↦ abW_A g d hi) (fun i hi ↦ abW_B g hi)
    (by rw [abW_off g hza hzb, ha]; exact hD), abW_off g hza hzb, abW_off g hma hmb, ha, hm,
    abW_abW g d, divAB_succ hk]
  split_ifs <;> rfl

/-! ## The flags' gadgets leave the operand and the accumulator -/

theorem pairS_abW {n aB bB A B : Nat} {P Q : Nat → Nat} (g : Word) (k : Nat)
    (hP : ∀ i < k, (P i < aB ∨ aB + n ≤ P i) ∧ (P i < bB ∨ bB + (n + 1) ≤ P i))
    (hQ : ∀ i < k, (Q i < aB ∨ aB + n ≤ Q i) ∧ (Q i < bB ∨ bB + (n + 1) ≤ Q i)) :
    pairS P Q (abW n aB bB A B g) k = abW n aB bB A B (pairS P Q g k) := by
  funext u
  by_cases hu : (u < aB ∨ aB + n ≤ u) ∧ (u < bB ∨ bB + (n + 1) ≤ u)
  · rw [abW_off _ hu.1 hu.2]
    exact pairS_agree P Q k (fun i hi ↦ ⟨abW_off g (hP i hi).1 (hP i hi).2,
      abW_off g (hQ i hi).1 (hQ i hi).2⟩) (abW_off g hu.1 hu.2)
  · have hne : ∀ i < k, u ≠ P i ∧ u ≠ Q i := fun i hi ↦
      ⟨fun e ↦ hu (e ▸ hP i hi), fun e ↦ hu (e ▸ hQ i hi)⟩
    rw [pairS_off P Q _ k hne]
    unfold abW
    simp only [seg]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem seg6_abW {n aB bB A B zB : Nat} (f : Nat → Bool) (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    seg zB 6 f (abW n aB bB A B g) = abW n aB bB A B (seg zB 6 f g) := by
  unfold abW
  rw [seg_comm (b := zB) (n := 6) (b' := bB) (n' := n + 1) (by omega),
    seg_comm (b := zB) (n := 6) (b' := aB) (n' := n) (by omega)]

theorem c6W_abW {n aB bB A B zB : Nat} (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    c6W zB (abW n aB bB A B g) = abW n aB bB A B (c6W zB g) := by
  unfold c6W
  rw [abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega), seg6_abW _ g hza hzb]

theorem d6W_abW {n aB bB A B zB : Nat} (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    d6W zB (abW n aB bB A B g) = abW n aB bB A B (d6W zB g) := by
  unfold d6W
  rw [abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega), seg6_abW _ g hza hzb]

/-- A stored flag's wire is in one of the two registers. -/
theorem flagWire_mem' {M j uB wB i : Nat} (h : (5 * j + i) / 2 < M) :
    ∃ q < M, flagWire M j uB wB i = uB + q ∨ flagWire M j uB wB i = wB + q := by
  rcases flagWire_cases (uB := uB) (wB := wB) h with ⟨e, _⟩ | ⟨e, _⟩
  · exact ⟨_, by omega, Or.inr e⟩
  · exact ⟨_, by omega, Or.inl e⟩

theorem fetchW_abW {n aB bB A B M j uB wB zB : Nat} (R : RplLay n M uB wB zB aB bB)
    (hM : ∀ i < 5, (5 * j + i) / 2 < M) (g : Word) :
    fetchW M j uB wB zB (abW n aB bB A B g) = abW n aB bB A B (fetchW M j uB wB zB g) := by
  have := R.au; have := R.aw; have := R.az; have := R.bu; have := R.bw; have := R.bz
  unfold fetchW
  refine pairS_abW g 5 (fun i hi ↦ ?_) (fun i hi ↦ ⟨by omega, by omega⟩)
  obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e] <;> omega

theorem storeW_abW {n aB bB A B M j uB wB zB : Nat} (R : RplLay n M uB wB zB aB bB)
    (hM : ∀ i < 5, (5 * j + i) / 2 < M) (g : Word) :
    storeW M j uB wB zB (abW n aB bB A B g) = abW n aB bB A B (storeW M j uB wB zB g) := by
  have := R.au; have := R.aw; have := R.az; have := R.bu; have := R.bw; have := R.bz
  unfold storeW
  refine pairS_abW g 5 (fun i hi ↦ ⟨by omega, by omega⟩) (fun i hi ↦ ?_)
  obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e] <;> omega

/-- The six flags of group `j` decompressed. -/
def recBits (n pad tr u0 w0 j : Nat) : Nat → Bool :=
  bits6 (recA n pad tr u0 w0 (3 * j)) (recM n pad tr u0 w0 (3 * j))
    (recA n pad tr u0 w0 (3 * j + 1)) (recM n pad tr u0 w0 (3 * j + 1))
    (recA n pad tr u0 w0 (3 * j + 2)) (recM n pad tr u0 w0 (3 * j + 2))

set_option maxHeartbeats 4000000 in
/-- **A group's flags fetched and decompressed**: the six flag wires hold the group's flags and
its stored wires are clear; compressing and storing them again gives the word back. -/
theorem flags_fetch {n pad tr M nG uB wB zB u0 w0 j : Nat} (L : RecLay n pad M nG uB wB zB)
    (hj : j < nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i) :
    d6W zB (fetchW M j uB wB zB g) =
      seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) ∧
    (∀ i < 5, fetchW M j uB wB zB g (flagWire M j uB wB i) = false) ∧
    storeW M j uB wB zB (c6W zB (seg zB 6 (recBits n pad tr u0 w0 j)
      (fetchW M j uB wB zB g))) = g := by
  have uw := L.uw; have uz := L.uz; have wz := L.wz
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have hPQ6 : ∀ i < 5, ∀ i' < 6, flagWire M j uB wB i ≠ zB + i' := by
    intro i hi i' hi' e
    obtain ⟨q, hq, e' | e'⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e'] at e <;>
      omega
  have hPQ : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i ≠ zB + i' :=
    fun i hi i' hi' ↦ hPQ6 i hi i' (by omega)
  have hPP : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i = flagWire M j uB wB i' → i = i' :=
    fun i hi i' hi' e ↦ by have := flagWire_inj2 uw (hM i hi) (hM i' hi') e; omega
  have hQQ : ∀ i < 5, ∀ i' < 5, zB + i = zB + i' → i = i' := fun _ _ _ _ e ↦ by omega
  have F1z : ∀ i < 5, fetchW M j uB wB zB g (zB + i) = recFlag n pad tr u0 w0 j i := by
    intro i hi
    unfold fetchW
    rw [pairS_Q hPQ hQQ hPP i hi, hz i (by omega), hf i hi, Bool.false_xor]
  have F1f : ∀ i < 5, fetchW M j uB wB zB g (flagWire M j uB wB i) = false := by
    intro i hi
    unfold fetchW
    rw [pairS_P hPQ hPP i hi, hz i (by omega)]
  have F1o : ∀ v, (∀ i < 5, v ≠ flagWire M j uB wB i ∧ v ≠ zB + i) →
      fetchW M j uB wB zB g v = g v := fun v h ↦ pairS_off _ _ _ 5 h
  have F15 : fetchW M j uB wB zB g (zB + 5) = false := by
    rw [F1o _ (fun i hi ↦ ⟨fun e ↦ hPQ6 i hi 5 (by omega) e.symm, by omega⟩), hz 5 (by omega)]
  have hv : c6bits (recA n pad tr u0 w0 (3 * j)) (recM n pad tr u0 w0 (3 * j))
      (recA n pad tr u0 w0 (3 * j + 1)) (recM n pad tr u0 w0 (3 * j + 1))
      (recA n pad tr u0 w0 (3 * j + 2)) (recM n pad tr u0 w0 (3 * j + 2)) 5 = false :=
    c6bits_five _ _ _ _ _ _ gsM_imp gsM_imp gsM_imp
  refine ⟨?_, F1f, ?_⟩
  · have F10 : fetchW M j uB wB zB g zB = recFlag n pad tr u0 w0 j 0 := by
      have := F1z 0 (by omega); rwa [Nat.add_zero] at this
    unfold d6W
    rw [F10, F1z 1 (by omega), F1z 2 (by omega), F1z 3 (by omega), F1z 4 (by omega), F15]
    unfold recFlag recBits
    rw [← hv, d6_c6]
  · have hc : c6W zB (seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g)) =
        seg zB 6 (recFlag n pad tr u0 w0 j) (fetchW M j uB wB zB g) := by
      have s0 : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) zB =
          recBits n pad tr u0 w0 j 0 := by
        have := seg_at (b := zB) (n := 6) (a := recBits n pad tr u0 w0 j)
          (f := fetchW M j uB wB zB g) (i := 0) (by omega)
        rwa [Nat.add_zero] at this
      unfold c6W
      rw [s0, seg_at (by omega), seg_at (by omega), seg_at (by omega), seg_at (by omega),
        seg_at (by omega), seg_idem]
      rfl
    rw [hc]
    unfold storeW
    funext v
    by_cases hv1 : ∃ i < 5, v = flagWire M j uB wB i
    · obtain ⟨i, hi, rfl⟩ := hv1
      rw [pairS_Q (fun a ha b hb e ↦ hPQ b hb a ha e.symm) hPP hQQ i hi,
        seg_out (by obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;>
          rw [e] <;> omega), seg_at (n := 6) (by omega), F1f i hi, Bool.false_xor, hf i hi]
    · by_cases hv2 : ∃ i < 5, v = zB + i
      · obtain ⟨i, hi, rfl⟩ := hv2
        rw [pairS_P (fun a ha b hb e ↦ hPQ b hb a ha e.symm) hQQ i hi,
          seg_out (by obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;>
            rw [e] <;> omega), F1f i hi, hz i (by omega)]
      · have hne : ∀ i < 5, v ≠ zB + i ∧ v ≠ flagWire M j uB wB i :=
          fun i hi ↦ ⟨fun e ↦ hv2 ⟨i, hi, e⟩, fun e ↦ hv1 ⟨i, hi, e⟩⟩
        rw [pairS_off _ _ _ 5 hne]
        by_cases h5 : v = zB + 5
        · subst h5
          rw [seg_at (by omega), hz 5 (by omega)]
          unfold recFlag
          exact hv
        · by_cases hz6 : zB ≤ v ∧ v < zB + 6
          · exact absurd ⟨v - zB, by omega, by omega⟩ hv2
          · rw [seg_out (by omega), F1o v (fun i hi ↦ ⟨(hne i hi).2, (hne i hi).1⟩)]

/-- The six flag wires after a group's flags are decompressed. -/
theorem recBits_seg {n pad tr u0 w0 j zB : Nat} (f : Word) {t : Nat} (ht : t < 3) :
    seg zB 6 (recBits n pad tr u0 w0 j) f (zB + 2 * t) = recA n pad tr u0 w0 (3 * j + t) ∧
      seg zB 6 (recBits n pad tr u0 w0 j) f (zB + 2 * t + 1) = recM n pad tr u0 w0 (3 * j + t) := by
  rw [seg_at (by omega), show zB + 2 * t + 1 = zB + (2 * t + 1) by omega, seg_at (by omega)]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **A group of the division after the first, on words**: on a word whose flag wires are clear
and whose stored wires hold the record's group `j`, it takes the registers from the division's
before step `3j` to its before step `3j + 3`, and leaves the rest. -/
theorem divGroup_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) (hj1 : 1 ≤ j) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ k, 3 * j ≤ k → k ≤ 3 * j + 3 →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n) :
    (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X
        (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).1 (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).2 g) =
      abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j + 3)).1 (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j + 3)).2 g := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  show storeW M j uB wB zB (c6W zB (divStepW n kap tau (nFix + 1 - (3 * j + 2)) K aB bB (zB + 4)
    (zB + 5) (divStepW n kap tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)
    (divStepW n kap tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1)
    (d6W zB (fetchW M j uB wB zB (abW n aB bB _ _ g))))))) = _
  rw [fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  rw [divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z0.1 z0.2
      (by omega) (by omega) (by omega) (by omega),
    divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z1.1 z1.2
      (by omega) (by omega) (by omega) (by omega),
    divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
      (by rw [show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
      (by omega) (by omega) (by omega) (by omega),
    c6W_abW _ az bz, storeW_abW R hM, hst]

/-- The swap of the operand and the accumulator's low wires on a word holding them. -/
theorem cswapMW_abW {n zM aB bB A B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hza : zM < aB ∨ aB + n ≤ zM) (hzb : zM < bB ∨ bB + (n + 1) ≤ zM) (hA : A < 2 ^ n)
    (hB : B < 2 ^ n) :
    cswapMW n zM aB bB (abW n aB bB A B g) =
      abW n aB bB (if g zM = true then B else A) (if g zM = true then A else B) g := by
  unfold cswapMW
  rw [cswapW_low _ _ A B (fun i hi ↦ abW_A g d hi) (fun i hi ↦ abW_B g hi) (by unfold Disj; omega),
    abW_off g hza hzb, cswapB_lt _ hA hB]
  show abW n aB bB _ _ (abW n aB bB A B g) = _
  rw [abW_abW g d]
  unfold cswapA
  rfl

/-- The operand XORed by the accumulator when the two hold the same number. -/
theorem cxRegW_abW {n aB bB A : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    cxRegW bB aB n (abW n aB bB A A g) = abW n aB bB 0 A g := by
  unfold cxRegW
  rw [seg_congr (a' := fun _ ↦ false) (fun k hk ↦ by
    rw [abW_A g d hk, show bB + k = bB + k from rfl, abW_B g (by omega), Bool.xor_self])]
  unfold abW
  rw [← seg_comm (b := bB) (n := n + 1) (b' := aB) (n' := n) (by omega), seg_idem]
  congr 1
  exact seg_congr fun k _ ↦ by simp

set_option maxHeartbeats 8000000 in
/-- The division's groups after the first, on words. -/
theorem divIter_X {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ k, 1 ≤ k → k ≤ 3 * nG →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n) :
    ∀ m, m + 1 ≤ nG →
      (Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k)) m).X
        (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).1
          (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).2 g) =
      abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * m + 3)).1
        (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * m + 3)).2 g := by
  intro m
  induction m with
  | zero => intro _; rw [Part.iter_X_zero]
  | succ m ih =>
    intro hm
    rw [Part.iter_X_succ, ih (by omega)]
    have e := divGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
      (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R (j := 1 + m)
      (by omega) (by omega) hz (hf (1 + m) (by omega))
      (fun k h1 h2 ↦ hb k (by omega) (by omega))
    rw [show 3 * (1 + m) = 3 * m + 3 by ring, show 3 * m + 3 + 3 = 3 * (m + 1) + 3 by ring] at e
    exact e

set_option maxHeartbeats 8000000 in
/-- **The division on words**: on a word holding `0` and `y` in the operand and the accumulator,
whose flag wires are clear and whose stored wires hold the record's flags, `iqGcdDiv` leaves the
accumulator at the division's last register and clears the operand, when the division's two
last registers agree. -/
theorem gcdDiv_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 1 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hy : y < 2 ^ n)
    (hb : ∀ k, 1 ≤ k → k ≤ 3 * nG →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n)
    (hfin : (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).1 =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).2) :
    (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X (abW n aB bB 0 y g) =
      abW n aB bB 0
        (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).2 g := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 hnG; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hnG hz (hf 0 hnG)
  -- the groups after the first
  have hiter := divIter_X (del := del) tape L R hz hf hb
  have hgX : ∀ R, (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X R =
      cxRegW bB aB n ((Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB
        (1 + k)) (nG - 1)).X (storeW M 0 uB wB zB (c6W zB (divStepW n kap tau (nFix - 1) K aB bB
          (zB + 4) (zB + 5) (divStepW n kap tau nFix K aB bB (zB + 2) (zB + 3)
            (cswapMW n (zB + 1) aB bB (d6W zB (fetchW M 0 uB wB zB R)))))))) := fun R ↦ rfl
  rw [hgX, fetchW_abW R hM0, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 0) (fetchW M 0 uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at z0 z1 z2
  rw [cswapMW_abW G ab (by omega) (by omega) (by omega) hy, z0.2]
  have d1 : (if recM n pad tr u0 w0 0 = true then y else 0) =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 1).1 ∧
      (if recM n pad tr u0 w0 0 = true then 0 else y) =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 1).2 := by
    simp only [divAB]
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [d1.1, d1.2]
  have e1 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab (by omega) (hb 1 (by omega) (by omega)).1
    (hb 1 (by omega) (by omega)).2 (hb 2 (by omega) (by omega)).1 (hb 2 (by omega) (by omega)).2
    z1.1 (by rw [show zB + 3 = zB + 2 + 1 by omega]; exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 2) (g := G) (zA := zB + 4) (zM := zB + 5) ab (by omega) (hb 2 (by omega) (by omega)).1
    (hb 2 (by omega) (by omega)).2 (hb 3 (by omega) (by omega)).1 (hb 3 (by omega) (by omega)).2
    (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
    (by rw [show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.add_sub_cancel] at e1 e2
  rw [show nFix + 1 - 2 = nFix - 1 by omega] at e2
  rw [e1, e2, c6W_abW _ az bz, storeW_abW R hM0, hst, hiter (nG - 1) (by omega),
    show 3 * (nG - 1) + 3 = 3 * nG by omega, hfin, cxRegW_abW g ab]

/-- **A step of the multiplication on a word holding its registers**, with the flags of the
record's step `nS − 1 − d` on the wires: the registers become the next ones. -/
theorem mulStep_abW {n kap tau nFix K aB bB zA zM y nS d : Nat} {fa fm : Nat → Bool} {g : Word}
    (d' : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hb0 : (mulAB n kap tau nFix K fa fm y nS d).1 < 2 ^ n)
    (hb1 : (mulAB n kap tau nFix K fa fm y nS d).2 < 2 ^ n)
    (ha : g zA = fa (nS - 1 - d)) (hm : g zM = fm (nS - 1 - d))
    (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) :
    mulStepW n kap tau (nFix + 1 - (nS - 1 - d)) K aB bB zA zM
        (abW n aB bB (mulAB n kap tau nFix K fa fm y nS d).1
          (mulAB n kap tau nFix K fa fm y nS d).2 g) =
      abW n aB bB (mulAB n kap tau nFix K fa fm y nS (d + 1)).1
        (mulAB n kap tau nFix K fa fm y nS (d + 1)).2 g := by
  rw [mulStepW_val hb0 hb1 (fun i hi ↦ abW_A g d' hi) (fun i hi ↦ abW_B g hi),
    abW_off g hza hzb, abW_off g hma hmb, ha, hm, abW_abW g d']
  rfl

/-- The operand XORed by the accumulator from a clear operand. -/
theorem cxRegW_abW0 {n aB bB B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    cxRegW bB aB n (abW n aB bB 0 B g) = abW n aB bB B B g := by
  unfold cxRegW
  rw [seg_congr (a' := B.testBit) (fun k hk ↦ by
    rw [abW_A g d hk, show bB + k = bB + k from rfl, abW_B g (by omega)]; simp)]
  unfold abW
  rw [← seg_comm (b := bB) (n := n + 1) (b' := aB) (n' := n) (by omega), seg_idem]

set_option maxHeartbeats 8000000 in
/-- **A group of the multiplication between the last and the first, on words**: it takes the
registers from after `3(nG − 1 − j)` undone steps to after three more, and leaves the rest. -/
theorem mulGroup_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, 3 * (nG - 1 - j) ≤ d → d ≤ 3 * (nG - 1 - j) + 3 →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X
        (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * (nG - 1 - j))).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0)
          y (3 * nG) (3 * (nG - 1 - j))).2 g) =
      abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * (nG - 1 - j) + 3)).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0)
          (recM n pad tr u0 w0) y (3 * nG) (3 * (nG - 1 - j) + 3)).2 g := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  show storeW M j uB wB zB (c6W zB (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 2)) K aB bB
    (zB + 4 - 2 * 2) (zB + 5 - 2 * 2) (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 1)) K aB bB
    (zB + 4 - 2 * 1) (zB + 5 - 2 * 1) (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 0)) K aB bB
    (zB + 4 - 2 * 0) (zB + 5 - 2 * 0)
    (d6W zB (fetchW M j uB wB zB (abW n aB bB _ _ g))))))) = _
  rw [fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  have k0 : 3 * j + 2 = 3 * nG - 1 - 3 * (nG - 1 - j) := by omega
  have k1 : 3 * j + 1 = 3 * nG - 1 - (3 * (nG - 1 - j) + 1) := by omega
  have k2 : 3 * j = 3 * nG - 1 - (3 * (nG - 1 - j) + 2) := by omega
  have e0 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j)) (g := G) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k0, show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
    (by rw [← k0, show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  have e1 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k1]; exact z1.1)
    (by rw [← k1, show zB + 3 = zB + 2 + 1 by omega]; exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 2) (g := G) (zA := zB) (zM := zB + 1) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k2]; exact z0.1) (by rw [← k2]; exact z0.2)
    (by omega) (by omega) (by omega) (by omega)
  rw [← k0] at e0
  rw [← k1] at e1
  rw [← k2] at e2
  rw [show zB + 4 - 2 * 2 = zB by omega, show zB + 5 - 2 * 2 = zB + 1 by omega,
    show zB + 4 - 2 * 1 = zB + 2 by omega, show zB + 5 - 2 * 1 = zB + 3 by omega,
    show zB + 4 - 2 * 0 = zB + 4 by omega, show zB + 5 - 2 * 0 = zB + 5 by omega,
    show 3 * j + 2 - 2 = 3 * j by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega,
    show 3 * j + 2 - 0 = 3 * j + 2 by omega, e0, e1, e2, c6W_abW _ az bz, storeW_abW R hM, hst]

set_option maxHeartbeats 8000000 in
/-- The multiplication's groups between the last and the first, on words. -/
theorem mulIter_X {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, d + 1 ≤ 3 * nG →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    ∀ m, m + 2 ≤ nG →
      (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
        (nG - 1 - (1 + k))) m).X
        (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * nG) 3).1
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) 3).2 g) =
      abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * m + 3)).1
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * m + 3)).2 g := by
  intro m
  induction m with
  | zero => intro _; rw [Part.iter_X_zero]
  | succ m ih =>
    intro hm
    rw [Part.iter_X_succ, ih (by omega)]
    have e := mulGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
      (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R
      (j := nG - 1 - (1 + m)) (by omega) hz (hf _ (by omega))
      (fun d h1 h2 ↦ hb d (by omega))
    rw [show 3 * (nG - 1 - (nG - 1 - (1 + m))) = 3 * m + 3 by omega,
      show 3 * m + 3 + 3 = 3 * (m + 1) + 3 by ring] at e
    exact e

set_option maxHeartbeats 16000000 in
/-- **The multiplication on words**: on a word holding `0` and `y` in the operand and the
accumulator, whose flag wires are clear and whose stored wires hold the record's flags,
`iqGcdMul` leaves the registers after the multiplication's last step and its swap under the
record's first second flag. -/
theorem gcdMul_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 2 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, d + 1 ≤ 3 * nG →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X (abW n aB bB 0 y g) =
      abW n aB bB
        (if recM n pad tr u0 w0 0 = true then
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).2
        else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).1)
        (if recM n pad tr u0 w0 0 = true then
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).1
        else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).2) g := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 (by omega); omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  -- the last group, by the group lemma
  have hlast : ∀ G, storeW M (nG - 1) uB wB zB (c6W zB
      (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
          (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5)
            (d6W zB (fetchW M (nG - 1) uB wB zB G)))))) =
      (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB (nG - 1)).X G := by
    intro G
    show _ = storeW M (nG - 1) uB wB zB (c6W zB (mulStepW n kap tau
      (nFix + 1 - (3 * (nG - 1) + 2 - 2)) K aB bB (zB + 4 - 2 * 2) (zB + 5 - 2 * 2)
      (mulStepW n kap tau (nFix + 1 - (3 * (nG - 1) + 2 - 1)) K aB bB (zB + 4 - 2 * 1)
      (zB + 5 - 2 * 1) (mulStepW n kap tau (nFix + 1 - (3 * (nG - 1) + 2 - 0)) K aB bB
      (zB + 4 - 2 * 0) (zB + 5 - 2 * 0) (d6W zB (fetchW M (nG - 1) uB wB zB G))))))
    rw [show zB + 4 - 2 * 2 = zB by omega, show zB + 5 - 2 * 2 = zB + 1 by omega,
      show zB + 4 - 2 * 1 = zB + 2 by omega, show zB + 5 - 2 * 1 = zB + 3 by omega,
      show zB + 4 - 2 * 0 = zB + 4 by omega, show zB + 5 - 2 * 0 = zB + 5 by omega,
      show 3 * (nG - 1) + 2 - 2 = 3 * nG - 3 by omega,
      show 3 * (nG - 1) + 2 - 1 = 3 * nG - 2 by omega,
      show 3 * (nG - 1) + 2 - 0 = 3 * nG - 1 by omega]
  -- the groups between
  have hiter := mulIter_X (del := del) tape L R hz hf hb
  have hgX : ∀ G, (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X G =
      storeW M 0 uB wB zB (c6W zB (cswapMW n (zB + 1) aB bB
        (mulStepW n kap tau nFix K aB bB (zB + 2) (zB + 3)
          (mulStepW n kap tau (nFix - 1) K aB bB (zB + 4) (zB + 5)
            (d6W zB (fetchW M 0 uB wB zB
              ((Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
                (nG - 1 - (1 + k))) (nG - 2)).X
                (storeW M (nG - 1) uB wB zB (c6W zB
                  (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
                    (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
                      (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5)
                        (d6W zB (fetchW M (nG - 1) uB wB zB (cxRegW bB aB n G))))))))))))))) :=
    fun G ↦ rfl
  rw [hgX, hlast, cxRegW_abW0 g ab]
  have e0 := mulGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
    (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R (j := nG - 1) (by omega)
    hz (hf _ (by omega)) (fun d h1 h2 ↦ hb d (by omega))
  rw [show 3 * (nG - 1 - (nG - 1)) = 0 by omega, Nat.zero_add] at e0
  rw [show abW n aB bB y y g = abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).2 g from rfl, e0, hiter (nG - 2) (by omega),
    show 3 * (nG - 2) + 3 = 3 * nG - 3 by omega]
  -- the first group
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L (show 0 < nG by omega)
    hz (hf 0 (by omega))
  rw [fetchW_abW R hM0, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 0) (fetchW M 0 uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at z0 z1 z2
  have e1 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * nG - 3) (g := G) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2
    (by rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show zB + 4 = zB + 2 * 2 by omega];
        exact z2.1)
    (by rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show zB + 5 = zB + 2 * 2 + 1 by omega];
        exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * nG - 3 + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2
    (by rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega]; exact z1.1)
    (by rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, show zB + 3 = zB + 2 + 1 by omega];
        exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show nFix + 1 - 2 = nFix - 1 by omega] at e1
  rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, Nat.add_sub_cancel,
    show 3 * nG - 3 + 1 + 1 = 3 * nG - 1 by omega] at e2
  rw [e1, e2, cswapMW_abW G ab (by omega) (by omega) (hb _ (by omega)).1 (hb _ (by omega)).2,
    z0.2, c6W_abW _ az bz, storeW_abW R hM0, hst]

/-! ## The replays' results -/

/-- A reduced number is the value of its residue. -/
theorem val_of_lt {N a : Nat} [NeZero N] (h : a < N) : (a : ZMod N).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- **The division's result**: when the record from `(u₀, w₀)`, `u₀ ≡ 0`, `w₀ ≡ 2x`, fits,
does not wrap and ends at `(1, 1)` and every step of the division is exact, its last registers
are both the value of `c`, `c·x = y`. -/
theorem divAB_result {n kap tau nFix K pad tr u0 w0 x y nS : Nat} {c : ZMod (2 ^ n - K)}
    (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnS : 1 ≤ nS)
    (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1) (hu0z : (u0 : ZMod (2 ^ n - K)) = 0)
    (hw0z : (w0 : ZMod (2 ^ n - K)) = 2 * x) (hy : y < 2 ^ n - K) (hc : c * x = y)
    (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k) (hnw : RecNoWrap n pad tr u0 w0 nS)
    (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : DivExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS).1 = c.val ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS).2 = c.val := by
  have hp : 0 < 2 ^ n - K := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  haveI : NeZero (2 ^ n - K) := ⟨by omega⟩
  obtain ⟨e1, e2, l1, l2⟩ := divAB_zmod hn hk hKo hK hu0 hw0 hu0z hw0z hy hc hfit hnw h nS hnS
    (le_refl _)
  rw [hend] at e1 e2
  simp only [Nat.cast_one, mul_one] at e1 e2
  exact ⟨by rw [← e1, val_of_lt l1], by rw [← e2, val_of_lt l2]⟩

/-- **The multiplication's result**: when the record fits, does not wrap and ends at `(1, 1)`
and every step of the multiplication is exact, after its last step and its swap under the
record's first second flag the operand is clear and the accumulator holds `x·y` modulo
`2^n − K`. -/
theorem mulAB_result {n kap tau nFix K pad tr u0 w0 x y nS : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnS : 1 ≤ nS) (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1)
    (hu0z : (u0 : ZMod (2 ^ n - K)) = 0) (hw0z : (w0 : ZMod (2 ^ n - K)) = 2 * x)
    (hy : y < 2 ^ n - K)
    (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k) (hnw : RecNoWrap n pad tr u0 w0 nS)
    (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : MulExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    (if recM n pad tr u0 w0 0 = true then
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).2
      else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).1)
        = 0 ∧
    (if recM n pad tr u0 w0 0 = true then
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).1
      else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).2)
        = ((x : ZMod (2 ^ n - K)) * y).val := by
  have hp2 : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  haveI : NeZero (2 ^ n - K) := ⟨by omega⟩
  obtain ⟨e1, e2, l1, l2⟩ := mulAB_zmod hn hk hKo hK hu0 hw0 hy hfit hnw hend h (nS - 1) (by omega)
  rw [show nS - (nS - 1) = 0 + 1 by omega] at e1 e2
  have hr := recStep_zmod (N := 2 ^ n - K) (hfit 0 (by omega)).1 (hfit 0 (by omega)).2
    hu0 hw0 (hnw 0 (by omega))
  simp only [recUW] at hr e1 e2
  have hz (c : Prop) [Decidable c] : (if c then -(0 : ZMod (2 ^ n - K)) else 0) = 0 := by
    split_ifs <;> simp
  rw [hu0z, hw0z] at hr
  replace hr := hr.trans (congrArg (HAdd.hAdd (2 * (x : ZMod (2 ^ n - K)))) (hz _))
  rw [add_zero, mul_comm (2 : ZMod (2 ^ n - K))] at hr
  have hx := two_mul_cancel hp2 hr
  unfold recStep at e1 e2
  have hm0 : recM n pad tr u0 w0 0 = gsM (gcdD n pad 0) (gcdT n pad tr 0) u0 w0 := rfl
  rw [hm0]
  generalize hs : mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)
    = s at e1 e2 l1 l2
  split_ifs at e1 e2 ⊢ with hm
  · refine ⟨?_, ?_⟩
    · rw [hu0z, mul_zero] at e2
      rw [← val_of_lt l2, e2, ZMod.val_zero]
    · rw [← val_of_lt l1, e1, hx, mul_comm]
  · refine ⟨?_, ?_⟩
    · rw [hu0z, mul_zero] at e1
      rw [← val_of_lt l1, e1, ZMod.val_zero]
    · rw [← val_of_lt l2, e2, hx, mul_comm]

#verify_clean gcdRecordW_done
#verify_clean divAB_result
#verify_clean mulAB_result
#verify_clean gcdDiv_abW
#verify_clean gcdMul_abW

end FormalRV.Audit.IonQ.Compilation.Run
