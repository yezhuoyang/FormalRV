import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame

/-!
# The words the loaded lookup-add `gLaRwAtLoaded` passes through

This module defines the words of `gLaRwAtLoaded`: two window copies load the zone's address, the
lookup-add adds the addressed entry into the target runway, and the two copies are undone (`lwX1` to
`lwX4`, with the zone stride `lwS` and the layout `LWLay`). It proves that the copies load the zone
with the exponent and multiplicand windows (`lw_addr`), that the lookup-add admits the loaded word
(`lw_A3`), and that after the uncopies the target holds `runwayLookupAdd` and the zone is clear
again (`lw_final`).
-/

set_option autoImplicit false

/-! ### `gLaRwAtLoaded`: the words the loaded lookup-add passes through

Two window copies load the zone's address, the lookup-add adds the addressed entry into the
target runway, and the two copies are undone. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (copyWindowN testBit_copyWindowN_at
  testBit_copyWindowN_off)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

section LWWords

theorem testBit_cwN_in {z w y j a q : Nat} (h1 : a ≤ q) (h2 : q < a + w) :
    (copyWindowN z w y j a w).testBit q =
      xor (z.testBit q) (z.testBit (y + j * w + (q - a))) := by
  obtain ⟨i, rfl⟩ : ∃ i, q = a + i := ⟨q - a, by omega⟩
  rw [testBit_copyWindowN_at z w y j a w i (by omega), Nat.add_sub_cancel_left]

theorem testBit_cwN_out {z w y j a q : Nat} (h : q < a ∨ a + w ≤ q) :
    (copyWindowN z w y j a w).testBit q = z.testBit q :=
  testBit_copyWindowN_off z w y j a w q (fun i hi he ↦ by omega)

theorem cwN_lt {dim z w y j a : Nat} (hz : z < 2 ^ dim) (ha : a + w ≤ dim) :
    copyWindowN z w y j a w < 2 ^ dim :=
  lt_of_bits (fun q hq ↦ by
    rw [testBit_cwN_out (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hq)))

/-- a window copy whose source and target avoid `[lo, hi)` -/
theorem bandFrame_cw (w y j a lo hi : Nat) (hs : y + j * w + w ≤ lo ∨ hi ≤ y + j * w)
    (ht : a + w ≤ lo ∨ hi ≤ a) : BandFrame (fun x ↦ copyWindowN x w y j a w) lo hi := by
  refine ⟨fun x q h1 h2 ↦ testBit_cwN_out (by omega), fun x x' hxy q hq ↦ ?_⟩
  show (copyWindowN x w y j a w).testBit q = (copyWindowN x' w y j a w).testBit q
  by_cases h : a ≤ q ∧ q < a + w
  · rw [testBit_cwN_in h.1 h.2, testBit_cwN_in h.1 h.2, hxy q hq, hxy _ (by omega)]
  · rw [testBit_cwN_out (by omega), testBit_cwN_out (by omega), hxy q hq]

/-- the zone stride, as the `.prog`'s `zoneStride` computes it -/
def lwS (wE wM : Nat) : Nat :=
  2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2)

/-- the three clears the loaded lookup-add's input and output share: the lookup-output area at
`ob`, the zone and the control -/
def lwClrN (P L ob zb S ctrl z : Nat) : Nat :=
  setRegN (setRegN (setRegN z ob (P * (L + 1)) 0) zb S 0) ctrl 1 1

def lwPreN (P L ob zb S ctrl cb M z : Nat) : Nat :=
  setRegN (lwClrN P L ob zb S ctrl z) cb M 0

def lwQN (P L g tg ob zb S ctrl eb ew sb k wE wM tOff : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (lwClrN P L ob zb S ctrl z) tg (P * L)
    (rlaN P L g (getRegN z tg (P * L))
      (T (tOff + getRegN z (eb + ew * wE) wE + 2 ^ wE * getRegN z (sb + k * wM) wM)))

/-- after the exponent window's copy -/
def lwX1 (P L ob zb ctrl cb eb ew wE wM W z : Nat) : Nat :=
  copyWindowN (lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z) wE eb ew zb wE

/-- after the multiplicand window's copy -/
def lwX2 (P L ob zb ctrl cb eb ew sb k wE wM W z : Nat) : Nat :=
  copyWindowN (lwX1 P L ob zb ctrl cb eb ew wE wM W z) wM sb k (zb + wE) wM

/-- after the lookup-add, its records forgotten -/
def lwX3 (P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff : Nat) (T : Nat → Nat) (z : Nat) :
    Nat :=
  setRegN (laQN P L g tg ob (wE + wM) zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl tOff T
      (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z))
    cb (cb + laM (wE + wM) W - cb) 0

/-- after the multiplicand window's uncopy -/
def lwX4 (P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff : Nat) (T : Nat → Nat) (z : Nat) :
    Nat :=
  copyWindowN (lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T z) wM sb k (zb + wE) wM

/-- the layout the chain uses, at the zone base `zb` -/
structure LWLay (dim W g L P tg ob zb ctrl cb eb ew sb k wE wM : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  la : LAGeom dim W g L P tg ob (wE + wM) zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
    (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl cb
  hze : zb + lwS wE wM ≤ eb + ew * wE
  hec : eb + ew * wE + wE ≤ ctrl
  hsz : sb + k * wM + wM ≤ zb
  hst : sb + k * wM + wM ≤ tg ∨ tg + P * L ≤ sb + k * wM
  hso : sb + k * wM + wM ≤ ob ∨ ob + P * (L + 1) ≤ sb + k * wM

variable {dim W g L P tg ob zb ctrl cb eb ew sb k wE wM tOff : Nat} {T : Nat → Nat}

theorem lw_regions (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) (q : Nat) :
    (tg ≤ q ∧ q < tg + P * L) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (zb ≤ q ∧ q < zb + wE) ∨ (zb + wE ≤ q ∧ q < zb + (wE + wM)) ∨
      (zb + (wE + wM) ≤ q ∧ q < zb + 2 * (wE + wM)) ∨
      (zb + 2 * (wE + wM) ≤ q ∧ q < zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ∨
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) ≤ q ∧ q < zb + lwS wE wM) ∨ q = ctrl ∨
      (cb ≤ q ∧ q < cb + laM (wE + wM) W) ∨
      (q < tg ∨ (tg + P * L ≤ q ∧ q < ob) ∨ (ob + P * (L + 1) ≤ q ∧ q < zb) ∨
        (zb + lwS wE wM ≤ q ∧ q < ctrl) ∨
        (ctrl < q ∧ q < cb) ∨ cb + laM (wE + wM) W ≤ q) := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  omega

theorem lw_lt (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) {z : Nat}
    (hz : z < 2 ^ dim) :
    lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z < 2 ^ dim ∧
    lwX1 P L ob zb ctrl cb eb ew wE wM W z < 2 ^ dim ∧
    lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z < 2 ^ dim := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have h0 : lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z < 2 ^ dim :=
    setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega))
      (by omega)
  have h1 : lwX1 P L ob zb ctrl cb eb ew wE wM W z < 2 ^ dim := cwN_lt h0 (by omega)
  exact ⟨h0, h1, cwN_lt h1 (by omega)⟩

theorem lw_lt34 (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) {z : Nat}
    (hz : z < 2 ^ dim) :
    lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T z < 2 ^ dim ∧
    lwX4 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T z < 2 ^ dim := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have h2 := (lw_lt G hz).2.2
  have h3 : lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T z < 2 ^ dim := by
    unfold lwX3 laQN laClrN
    exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt
      (setRegN_lt h2 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
      (by omega)
  exact ⟨h3, cwN_lt h3 (by omega)⟩

/-- the two copies load the zone with the exponent window and multiplicand window `k` -/
theorem lw_addr (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) (z : Nat) :
    tOff + getRegN (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z) zb (wE + wM) =
      tOff + getRegN z (eb + ew * wE) wE + 2 ^ wE * getRegN z (sb + k * wM) wM := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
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
  by_cases h1 : i < wE
  · rw [ite_eq_left h1, testBit_getRegN, decide_eq_true (show i < wE + wM by omega),
      decide_eq_true h1, Bool.true_and, Bool.true_and]
    simp (disch := omega) only [lwX2, lwX1, lwPreN, lwClrN, testBit_cwN_in, testBit_cwN_out,
      testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit, Bool.false_xor,
      Nat.add_sub_cancel_left]
  · rw [ite_eq_right h1, testBit_getRegN]
    by_cases h2 : i < wE + wM
    · have e2 : zb + i - (zb + wE) = i - wE := by omega
      rw [decide_eq_true h2, decide_eq_true (show i - wE < wM by omega), Bool.true_and,
        Bool.true_and]
      simp (disch := omega) only [lwX2, lwX1, lwPreN, lwClrN, testBit_cwN_in, testBit_cwN_out,
        testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit, Bool.false_xor, e2]
    · rw [decide_eq_false h2, decide_eq_false (show ¬ i - wE < wM by omega), Bool.false_and,
        Bool.false_and]

theorem lw_tgt (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) (z : Nat) :
    getRegN (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z) tg (P * L) = getRegN z tg (P * L) := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  exact getRegN_congr (fun j hj ↦ by
    simp (disch := omega) only [lwX2, lwX1, lwPreN, lwClrN, testBit_cwN_out, testBit_setRegN_out])

/-- the lookup-add admits the loaded word -/
theorem lw_A3 (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) (z : Nat) :
    laPreN P L ob (wE + wM) (zb + (wE + wM)) (zb + 2 * (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl cb W
      (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z) =
      lwX2 P L ob zb ctrl cb eb ew sb k wE wM W z := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  unfold laPreN laClrN
  apply Nat.eq_of_testBit_eq
  intro q
  rcases lw_regions G q with h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [lwX2, lwX1, lwPreN, lwClrN, testBit_cwN_in, testBit_cwN_out,
      testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit]

/-- after the uncopies: the target holds `runwayLookupAdd`, the zone is clear again -/
theorem lw_final (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM) (z : Nat) :
    copyWindowN (lwX4 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T z) wE eb ew zb wE =
      setRegN (lwQN P L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tOff T z) cb
        (cb + laM (wE + wM) W - cb) 0 := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  unfold lwX4 lwX3 laQN
  rw [lw_tgt G z, lw_addr G z]
  unfold lwQN
  apply Nat.eq_of_testBit_eq
  intro q
  rcases lw_regions G q with h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [lwX2, lwX1, lwPreN, lwClrN, laClrN, testBit_cwN_in,
      testBit_cwN_out, testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit,
      Bool.false_xor, Bool.xor_self]

#verify_clean lw_addr
#verify_clean lw_A3
#verify_clean lw_final

end LWWords

end FormalRV.Audit.SharedGadgets.FullState
