import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.CopyFoldedRow

/-!
# The words of `gLaRwAtLoaded` with a folded source

This module defines the words of `gLaRwAtLoaded` reading a folded source: the exponent window is
copied as before, window `k` of the folded source's virtual word is xor-ed into the zone, the
lookup-add adds the addressed entry into the target, and both copies are undone (`lrX2` to `lrX4`,
layout `LRLay`). The virtual window reads only the source register, which no other step touches
(`vw_congr`, `lr_src`); the module proves `lr_addr`, `lr_A3` and `lr_final`, the folded-source
counterparts of the loaded words' facts.
-/

set_option autoImplicit false

/-! ## `gLaRwAtLoaded` with a folded source: the words

The exponent window is copied as before; window `k` of the folded source's virtual word is
xor-ed into the zone; the lookup-add adds the addressed entry into the target; both copies are
undone. The virtual window reads only the source register, which no other step touches. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (copyWindowN)
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

/-! ### The virtual window reads only the source register -/

theorem vwPos_ge {P G L R v : Nat} : R ≤ vwPosN P G L R v := by
  unfold vwPosN; split_ifs <;> omega

theorem vw_congr {P G L R W k x y : Nat} (hP : 0 < P) (hG : 0 < G) (hGL : G ≤ L)
    (h : ∀ q, R ≤ q → q < R + P * (L + 1) → x.testBit q = y.testBit q) :
    vwWindowN P G L R W k x = vwWindowN P G L R W k y := by
  unfold vwWindowN
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  split_ifs with hv
  · unfold bitN
    rw [h _ vwPos_ge (vwPos_lt hP hG hGL hv)]
  · rfl

/-- the virtual window has `W` bits -/
theorem vwWindow_lt {P G L R W k z : Nat} : vwWindowN P G L R W k z < 2 ^ W := by
  have h := digits_lt (L := 1) (n := W) (a := fun i ↦ if k * W + i < vwWidthN P G L then
    bitN z (vwPosN P G L R (k * W + i)) else 0) (fun i _ ↦ by
      split_ifs
      · exact bitN_lt_two _ _
      · norm_num)
  simp only [Nat.mul_one] at h
  exact h

theorem testBit_xorRegN_in {z b n v q : Nat} (h1 : b ≤ q) (h2 : q < b + n) :
    (xorRegN z b n v).testBit q = xor (z.testBit q) (v.testBit (q - b)) := by
  rw [testBit_xorRegN, ite_eq_left ⟨h1, h2⟩]

theorem testBit_xorRegN_out {z b n v q : Nat} (h : q < b ∨ b + n ≤ q) :
    (xorRegN z b n v).testBit q = z.testBit q := by
  rw [testBit_xorRegN, ite_eq_right (by omega)]

theorem xorRegN_lt' {dim z b n v : Nat} (hz : z < 2 ^ dim) (hb : b + n ≤ dim) :
    xorRegN z b n v < 2 ^ dim := by
  unfold xorRegN; exact setRegN_lt hz hb

/-! ### The words -/

/-- the loaded lookup-add's output: the entry at the exponent and virtual windows -/
def lrQN (P L g tg ob zb S ctrl eb ew sr k wE wM tOff : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (lwClrN P L ob zb S ctrl z) tg (P * L)
    (rlaN P L g (getRegN z tg (P * L))
      (T (tOff + getRegN z (eb + ew * wE) wE + 2 ^ wE * vwWindowN P g L sr wM k z)))

/-- after the virtual window's copy -/
def lrX2 (P L g ob zb ctrl cb eb ew sr k wE wM W z : Nat) : Nat :=
  xorRegN (lwX1 P L ob zb ctrl cb eb ew wE wM W z) (zb + wE) wM
    (vwWindowN P g L sr wM k (lwX1 P L ob zb ctrl cb eb ew wE wM W z))

/-- after the lookup-add, its records forgotten -/
def lrX3 (P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff : Nat) (T : Nat → Nat) (z : Nat) :
    Nat :=
  setRegN (laQN P L g tg ob (wE + wM) zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl tOff T
      (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z))
    cb (cb + laM (wE + wM) W - cb) 0

/-- after the virtual window's uncopy -/
def lrX4 (P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff : Nat) (T : Nat → Nat) (z : Nat) :
    Nat :=
  xorRegN (lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z) (zb + wE) wM
    (vwWindowN P g L sr wM k (lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z))

/-- the layout: the folded source register lies before the lookup-output area, apart from the
target -/
structure LRLay (dim W g L P tg ob zb ctrl cb eb ew sr wE wM : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  la : LAGeom dim W g L P tg ob (wE + wM) zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
    (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl cb
  hze : zb + lwS wE wM ≤ eb + ew * wE
  hec : eb + ew * wE + wE ≤ ctrl
  hso : sr + P * (L + 1) ≤ ob
  hst : sr + P * (L + 1) ≤ tg ∨ tg + P * (L + 1) ≤ sr

variable {dim W g L P tg ob zb ctrl cb eb ew sr k wE wM tOff : Nat} {T : Nat → Nat}

theorem lr_facts (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) :
    0 < P ∧ 0 < g ∧ g ≤ L := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  refine ⟨?_, hg, hgL⟩
  rcases Nat.eq_zero_or_pos P with h | h
  · subst h; simp at hWP; omega
  · exact h

/-- the source register's bits survive every step but the lookup-add's own target -/
theorem lr_src (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (z : Nat) :
    vwWindowN P g L sr wM k (lwX1 P L ob zb ctrl cb eb ew wE wM W z) =
      vwWindowN P g L sr wM k z ∧
    vwWindowN P g L sr wM k (lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z) =
      vwWindowN P g L sr wM k z := by
  obtain ⟨hP, hg0, hgL⟩ := lr_facts G
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL', hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have h1 : vwWindowN P g L sr wM k (lwX1 P L ob zb ctrl cb eb ew wE wM W z) =
      vwWindowN P g L sr wM k z := vw_congr hP hg0 hgL (fun q h1 h2 ↦ by
    simp (disch := omega) only [lwX1, lwPreN, lwClrN, testBit_cwN_out, testBit_setRegN_out])
  refine ⟨h1, ?_⟩
  apply vw_congr hP hg0 hgL
  intro q h1 h2
  simp (disch := omega) only [lrX3, laQN, laClrN, lrX2, lwX1, lwPreN, lwClrN, testBit_cwN_out,
    testBit_setRegN_out, testBit_xorRegN_out]

theorem lr_lt (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) {z : Nat}
    (hz : z < 2 ^ dim) :
    lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z < 2 ^ dim ∧
    lwX1 P L ob zb ctrl cb eb ew wE wM W z < 2 ^ dim ∧
    lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z < 2 ^ dim := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have h0 : lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z < 2 ^ dim :=
    setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega))
      (by omega)
  have h1 : lwX1 P L ob zb ctrl cb eb ew wE wM W z < 2 ^ dim := cwN_lt h0 (by omega)
  exact ⟨h0, h1, xorRegN_lt' h1 (by omega)⟩

theorem lr_lt34 (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) {z : Nat}
    (hz : z < 2 ^ dim) :
    lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z < 2 ^ dim ∧
    lrX4 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z < 2 ^ dim := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have h2 := (lr_lt (k := k) G hz).2.2
  have h3 : lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z < 2 ^ dim := by
    unfold lrX3 laQN laClrN
    exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt
      (setRegN_lt h2 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
      (by omega)
  exact ⟨h3, xorRegN_lt' h3 (by omega)⟩

/-- the two copies load the zone with the exponent window and virtual window `k` -/
theorem lr_addr (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (z : Nat) :
    tOff + getRegN (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z) zb (wE + wM) =
      tOff + getRegN z (eb + ew * wE) wE + 2 ^ wE * vwWindowN P g L sr wM k z := by
  have hsrc := (lr_src (k := k) (tOff := 0) (T := fun _ ↦ 0) G z).1
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  rw [Nat.add_assoc]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, Nat.add_comm (getRegN z (eb + ew * wE) wE),
    Nat.testBit_two_pow_mul_add _ (getRegN_lt z _ wE) i]
  unfold lrX2
  rw [hsrc]
  by_cases h1 : i < wE
  · rw [ite_eq_left h1, testBit_getRegN, decide_eq_true (show i < wE + wM by omega),
      decide_eq_true h1, Bool.true_and, Bool.true_and]
    simp (disch := omega) only [lwX1, lwPreN, lwClrN, testBit_cwN_in,
      testBit_xorRegN_out, testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit,
      Bool.false_xor, Nat.add_sub_cancel_left]
  · rw [ite_eq_right h1]
    by_cases h2 : i < wE + wM
    · have e2 : zb + i - (zb + wE) = i - wE := by omega
      rw [decide_eq_true h2, Bool.true_and]
      simp (disch := omega) only [lwX1, lwPreN, lwClrN, testBit_cwN_out, testBit_xorRegN_in,
        testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit, Bool.false_xor, e2]
    · rw [decide_eq_false h2, Bool.false_and, Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le vwWindow_lt (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem lr_regions (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (q : Nat) :
    (tg ≤ q ∧ q < tg + P * L) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (zb ≤ q ∧ q < zb + wE) ∨ (zb + wE ≤ q ∧ q < zb + (wE + wM)) ∨
      (zb + (wE + wM) ≤ q ∧ q < zb + 2 * (wE + wM)) ∨
      (zb + 2 * (wE + wM) ≤ q ∧ q < zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ∨
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) ≤ q ∧ q < zb + lwS wE wM) ∨ q = ctrl ∨
      (cb ≤ q ∧ q < cb + laM (wE + wM) W) ∨
      (q < tg ∨ (tg + P * L ≤ q ∧ q < ob) ∨ (ob + P * (L + 1) ≤ q ∧ q < zb) ∨
        (zb + lwS wE wM ≤ q ∧ q < ctrl) ∨
        (ctrl < q ∧ q < cb) ∨ cb + laM (wE + wM) W ≤ q) := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  omega

theorem lr_tgt (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (z : Nat) :
    getRegN (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z) tg (P * L) =
      getRegN z tg (P * L) := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  exact getRegN_congr (fun j hj ↦ by
    simp (disch := omega) only [lrX2, lwX1, lwPreN, lwClrN, testBit_xorRegN_out,
      testBit_cwN_out, testBit_setRegN_out])

/-- the lookup-add admits the loaded word -/
theorem lr_A3 (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (z : Nat) :
    laPreN P L ob (wE + wM) (zb + (wE + wM)) (zb + 2 * (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl cb W
      (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z) =
      lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W z := by
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  unfold laPreN laClrN
  apply Nat.eq_of_testBit_eq
  intro q
  rcases lr_regions G q with h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [lrX2, lwX1, lwPreN, lwClrN, testBit_cwN_in, testBit_cwN_out,
      testBit_xorRegN_in, testBit_xorRegN_out, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit]

/-- after the uncopies: the target holds `runwayLookupAdd`, the zone is clear again -/
theorem lr_final (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM) (z : Nat) :
    copyWindowN (lrX4 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T z) wE eb ew zb wE =
      setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff T z) cb
        (cb + laM (wE + wM) W - cb) 0 := by
  have hs := lr_src (k := k) (tOff := tOff) (T := T) G z
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  unfold lrX4
  rw [hs.2]
  unfold lrX3 laQN
  rw [lr_tgt G z, lr_addr (tOff := tOff) G z]
  unfold lrQN lrX2
  rw [hs.1]
  apply Nat.eq_of_testBit_eq
  intro q
  rcases lr_regions G q with h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [lwX1, lwPreN, lwClrN, laClrN, testBit_cwN_in,
      testBit_cwN_out, testBit_xorRegN_in, testBit_xorRegN_out, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, Bool.false_xor, Bool.xor_self]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.lr_A3
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.lr_final
