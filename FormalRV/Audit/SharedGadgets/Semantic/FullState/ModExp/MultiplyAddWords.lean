import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MarginalLoop
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# The words of one `gMultiplyAddRwLoaded` pass

This module defines the words of one multiply-add pass. Window `k` of the source register addresses
entry `k` of the pass's table, and each `gLaRwAtLoaded` row adds that entry into the target
register, one runway piece of `bits` bits since `gSep = pieceLen = bits` (`maPS`, `maAccN`, `maStN`,
layout `MALay`). It proves that window `k`'s row admits and advances the word before it (`ma_adm`,
`ma_step`) and composes the windows through any rows that fix and write those words (`ma_chainV`).
-/

set_option autoImplicit false

/-! ### `gMultiplyAddRwLoaded`: the words of one pass

Window `k` of the source register addresses entry `k` of the pass's table; each
`gLaRwAtLoaded` row adds that entry into the target register (one runway piece of `bits` bits,
since `gSep = pieceLen = bits`). -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (passSumN)

section MAWords

theorem rlaN_one (L g x y : Nat) : rlaN 1 L g x y = (x % 2 ^ L + y % 2 ^ g) % 2 ^ L := by
  simp [rlaN]

/-- the source's `gePassSum` over the first `k` windows (`passSumN` at `k = numWinMul`) -/
def maPS (T : Nat → Nat) (m pass nW tSize wE wM y e k : Nat) : Nat :=
  ∑ j ∈ Finset.range k,
    T (((2 * m + pass) * nW + j) * tSize + e + 2 ^ wE * ((y >>> (j * wM)) % 2 ^ wM))

theorem maPS_full (T : Nat → Nat) (m pass nW tSize wE wM y e : Nat) :
    maPS T m pass nW tSize wE wM y e nW = passSumN wE wM y e m pass nW tSize T := rfl

/-- both registers' carry bands, the zones and the control -/
def maClrN (bits pb wb az nZ ctrl z : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN z (pb + bits) (bits + 1) 0) (wb + bits) (bits + 1) 0) az nZ
    0) ctrl 1 1

def maPreN (bits pb wb az nZ ctrl cb nR z : Nat) : Nat :=
  setRegN (maClrN bits pb wb az nZ ctrl z) cb nR 0

/-- the target after the first `k` windows' entries -/
def maAccN (T : Nat → Nat) (bits tg sr eW m pass nW tSize wE wM k z : Nat) : Nat :=
  (getRegN z tg bits + maPS T m pass nW tSize wE wM (getRegN z sr bits) (getRegN z eW wE) k) %
    2 ^ bits

def maQN (T : Nat → Nat) (bits pb wb tg sr az nZ ctrl eW m pass nW tSize wE wM z : Nat) : Nat :=
  setRegN (maClrN bits pb wb az nZ ctrl z) tg bits
    (maAccN T bits tg sr eW m pass nW tSize wE wM nW z)

/-- the word before window `k`'s row -/
def maStN (T : Nat → Nat) (bits pb wb tg sr az nZ ctrl cb nR eW m pass nW tSize wE wM k z : Nat) :
    Nat :=
  setRegN (maPreN bits pb wb az nZ ctrl cb nR z) tg bits
    (maAccN T bits tg sr eW m pass nW tSize wE wM k z)

/-- window `k`'s row: its admitted words and its output, records cleared -/
def maInp (bits tg az S ctrl cb M k : Nat) : Nat → Nat :=
  lwPreN 1 bits (tg + 1 * bits) az S ctrl (cb + k * M) M

def maOut (T : Nat → Nat) (bits tg sr az S ctrl cb M eb ew m pass nW tSize wE wM k : Nat) :
    Nat → Nat := fun z ↦
  setRegN (lwQN 1 bits bits tg (tg + 1 * bits) az S ctrl eb ew sr k wE wM
    (((2 * m + pass) * nW + k) * tSize) T z) (cb + k * M) (cb + k * M + M - (cb + k * M)) 0

/-- the pass's layout: source and target are the two registers, in either order -/
structure MALay (dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hb : 0 < bits
  hnwr : nW * wM ≤ 2 * bits + 1
  hpw : pb + (2 * bits + 1) ≤ wb
  hwz : wb + (2 * bits + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + nW * laM (wE + wM) W ≤ dim
  hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb)

variable {dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb m pass tSize : Nat} {T : Nat → Nat}

theorem maAcc_succ (k z : Nat) :
    (maAccN T bits tg sr (eb + ew * wE) m pass nW tSize wE wM k z % 2 ^ bits +
      T (((2 * m + pass) * nW + k) * tSize + getRegN z (eb + ew * wE) wE +
        2 ^ wE * ((getRegN z sr bits >>> (k * wM)) % 2 ^ wM)) % 2 ^ bits) % 2 ^ bits =
      maAccN T bits tg sr (eb + ew * wE) m pass nW tSize wE wM (k + 1) z := by
  unfold maAccN maPS
  rw [Finset.sum_range_succ, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem ma_tgt (k z : Nat) :
    getRegN (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) tg (1 * bits) =
      maAccN T bits tg sr (eb + ew * wE) m pass nW tSize wE wM k z := by
  unfold maStN maAccN
  rw [Nat.one_mul, getRegN_setRegN_same, Nat.mod_mod]

theorem ma_eW (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) (k z : Nat) :
    getRegN (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) (eb + ew * wE) wE =
      getRegN z (eb + ew * wE) wE := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have e1 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact getRegN_congr (fun j hj ↦ by
    simp (disch := omega) only [maStN, maPreN, maClrN, testBit_setRegN_out])

theorem ma_src (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) (z : Nat) :
    getRegN (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) (sr + k * wM) wM =
      (getRegN z sr bits >>> (k * wM)) % 2 ^ wM := by
  rw [Nat.shiftRight_eq_div_pow]
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have hkw : (k + 1) * wM ≤ nW * wM := Nat.mul_le_mul_right wM hk
  have e1 : (k + 1) * wM = k * wM + wM := Nat.succ_mul k wM
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_getRegN]
  by_cases hi : i < wM
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
    have e2 : sr + (i + k * wM) = sr + k * wM + i := by omega
    rw [e2]
    by_cases hb2 : i + k * wM < bits
    · rw [decide_eq_true hb2, Bool.true_and]
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := omega) only [maStN, maPreN, maClrN, testBit_setRegN_out]
    · rw [decide_eq_false hb2, Bool.false_and]
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := omega) only [maStN, maPreN, maClrN, testBit_setRegN_out,
          testBit_setRegN_in, Nat.zero_testBit]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- window `k`'s row takes the word before it to the word before window `k + 1` -/
theorem ma_step (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) (z : Nat) :
    maOut T bits tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) eb ew m pass nW tSize wE wM k
      (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z) =
      maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM (k + 1) z := by
  have hA := ma_tgt (T := T) (pb := pb) (wb := wb) (tg := tg) (sr := sr) (az := az) (ctrl := ctrl)
    (cb := cb) (W := W) (eb := eb) (ew := ew) (m := m) (pass := pass) (nW := nW) (tSize := tSize)
    (wE := wE) (wM := wM) (bits := bits) k z
  have hE := ma_eW (T := T) (m := m) (pass := pass) (tSize := tSize) G k z
  have hS := ma_src (T := T) (m := m) (pass := pass) (tSize := tSize) G hk z
  unfold maOut lwQN
  rw [hA, hE, hS, rlaN_one, maAcc_succ]
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS' : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have hkS : (k + 1) * lwS wE wM ≤ nW * lwS wE wM := Nat.mul_le_mul_right _ hk
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * lwS wE wM = k * lwS wE wM + lwS wE wM := Nat.succ_mul _ _
  have e2 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W := Nat.succ_mul _ _
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (tg ≤ q ∧ q < tg + bits) ∨ (tg + bits ≤ q ∧ q < tg + bits + (bits + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨ q = ctrl ∨
      (cb + k * laM (wE + wM) W ≤ q ∧ q < cb + k * laM (wE + wM) W + laM (wE + wM) W) ∨
      ((q < tg ∨ tg + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + k * laM (wE + wM) W ∨ cb + k * laM (wE + wM) W + laM (wE + wM) W ≤ q)) := by
    omega
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with h | h | h | h | h | h <;>
    simp (disch := omega) only [maStN, maPreN, maClrN, lwClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, Nat.one_mul]

/-- window `k`'s row admits the word before it -/
theorem ma_adm (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) (z : Nat) :
    maInp bits tg az (lwS wE wM) ctrl cb (laM (wE + wM) W) k
      (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z) =
      maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS' : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have hkS : (k + 1) * lwS wE wM ≤ nW * lwS wE wM := Nat.mul_le_mul_right _ hk
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * lwS wE wM = k * lwS wE wM + lwS wE wM := Nat.succ_mul _ _
  have e2 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W := Nat.succ_mul _ _
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  unfold maInp lwPreN lwClrN
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (tg ≤ q ∧ q < tg + bits) ∨ (tg + bits ≤ q ∧ q < tg + bits + (bits + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨ q = ctrl ∨
      (cb + k * laM (wE + wM) W ≤ q ∧ q < cb + k * laM (wE + wM) W + laM (wE + wM) W) ∨
      ((q < tg ∨ tg + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + k * laM (wE + wM) W ∨ cb + k * laM (wE + wM) W + laM (wE + wM) W ≤ q)) := by
    omega
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with h | h | h | h | h | h <;>
    simp (disch := omega) only [maStN, maPreN, maClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, Nat.one_mul]

theorem ma_lt (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) (k : Nat) {z : Nat}
    (hz : z < 2 ^ dim) :
    maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z < 2 ^ dim := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  unfold maStN maPreN maClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

theorem ma_fI (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) :
    BandFrame (maInp bits tg az (lwS wE wM) ctrl cb (laM (wE + wM) W) k) cb
      (cb + k * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have hkS : (k + 1) * lwS wE wM ≤ nW * lwS wE wM := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * lwS wE wM = k * lwS wE wM + lwS wE wM := Nat.succ_mul _ _
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact (((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem ma_fO (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) :
    BandFrame (maOut T bits tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) eb ew m pass nW tSize
      wE wM k) cb (cb + k * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  have hkS : (k + 1) * lwS wE wM ≤ nW * lwS wE wM := Nat.mul_le_mul_right _ hk
  have hkw : (k + 1) * wM ≤ nW * wM := Nat.mul_le_mul_right wM hk
  have e1 : (k + 1) * lwS wE wM = k * lwS wE wM + lwS wE wM := Nat.succ_mul _ _
  have e2 : (k + 1) * wM = k * wM + wM := Nat.succ_mul k wM
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  unfold maOut lwQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on ?_ tg (1 * bits) _ (Or.inl (by omega)) ?_)
    _ _ (fun _ ↦ 0) (Or.inr le_rfl) (fun _ _ _ ↦ rfl)
  · unfold lwClrN
    exact ((bandFrame_setRegN (tg + 1 * bits) (1 * (bits + 1)) 0 cb (cb + k * laM (wE + wM) W)
      (Or.inl (by omega))).comp (bandFrame_setRegN az (lwS wE wM) 0 cb
        (cb + k * laM (wE + wM) W) (Or.inl (by omega)))).comp
      (bandFrame_setRegN ctrl 1 1 cb (cb + k * laM (wE + wM) W) (Or.inl (by omega)))
  · intro x y hxy
    rw [getRegN_congr (fun j hj ↦ hxy (tg + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (eb + ew * wE + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (sr + k * wM + j) (Or.inl (by omega)))]

theorem ma_st0 (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM 0 z =
      maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  unfold maStN maAccN maPS
  simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (getRegN_lt z tg bits)]
  apply setRegN_self
  intro S hS
  rw [testBit_getRegN, decide_eq_true hS, Bool.true_and]
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_out]

theorem ma_final (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM nW z =
      setRegN (maQN T bits pb wb tg sr az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW tSize
        wE wM z) cb (cb + nW * laM (wE + wM) W - cb) 0 := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hts⟩ := G
  unfold maStN maPreN maQN
  rw [Nat.add_sub_cancel_left]
  exact setRegN_comm (Or.inr (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega))

/-- the pass's windows in sequence, each read through any row that fixes the word before it
and writes the word after it, on inputs precomposed with `v` -/
theorem ma_chainV (G : MALay dim W bits pb wb tg sr az eb ew nW wE wM ctrl cb)
    (C : Nat → BaseCom dim) (inp out : Nat → Nat → Nat)
    (hC : ∀ k, k < nW → MargAction (C k) (inp k)
      (restWires dim (gapWires dim (cb + k * laM (wE + wM) W)
        (cb + k * laM (wE + wM) W + laM (wE + wM) W))) (out k))
    (hI : ∀ k, k < nW → BandFrame (inp k) cb (cb + k * laM (wE + wM) W))
    (hO : ∀ k, k < nW → BandFrame (out k) cb (cb + k * laM (wE + wM) W))
    (hR : ∀ k, k < nW → ∀ x, x < 2 ^ dim → inp k x = x → ∀ q, cb + k * laM (wE + wM) W ≤ q →
      q < cb + k * laM (wE + wM) W + laM (wE + wM) W → (out k x).testBit q = false)
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix : ∀ k, k < nW → ∀ z,
      inp k (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k (v z)) =
      maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k (v z))
    (hstep : ∀ k, k < nW → ∀ z,
      out k (maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k (v z)) =
      maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM (k + 1) (v z))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)))
      (c_eval ((List.range nW).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip)
        (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
          (nW * laM (wE + wM) W) (v z)) α *
          (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
            (nW * laM (wE + wM) W) (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (maQN T bits pb wb tg sr az (nW * lwS wE wM) ctrl
          (eb + ew * wE) m pass nW tSize wE wM (v z)) cb (cb + nW * laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (maQN T bits pb wb tg sr az (nW * lwS wE wM) ctrl
          (eb + ew * wE) m pass nW tSize wE wM (v z)) cb (cb + nW * laM (wE + wM) W - cb) 0)
          α)ᴴ := by
  have h0 : (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (v z)) = (fun z ↦ maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb
        (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM 0 (v z)) :=
    funext (fun z ↦ (ma_st0 G (v z)).symm)
  have hn : (fun z ↦ setRegN (maQN T bits pb wb tg sr az (nW * lwS wE wM) ctrl (eb + ew * wE) m
      pass nW tSize wE wM (v z)) cb (cb + nW * laM (wE + wM) W - cb) 0) =
      (fun z ↦ maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM nW (v z)) :=
    funext (fun z ↦ (ma_final G (v z)).symm)
  rw [h0, hn]
  exact margLoop C inp out
    (fun k z ↦ maStN T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k (v z)) nW G.hcbd hC hI hO hR
    (fun k hk z hz ↦ ⟨ma_lt G k (hv z hz), hfix k hk z⟩) (fun k hk z ↦ (hstep k hk z).symm) α

#verify_clean ma_chainV
#verify_clean ma_step
#verify_clean ma_adm

end MAWords

end FormalRV.Audit.SharedGadgets.FullState
