import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MarginalLoop
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddWords
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# The words of the `gModExpIdealLoaded` multiplication loop

This module defines the words of the multiplication loop of `gModExpIdealLoaded`. Multiplication `m`
reads exponent window `m` and updates both registers; after `r` of them the registers hold the two
halves of the production state, the source's `geModState` (`meSN`, `meStN`, layout `MELay`). It proves
that each multiplication admits and advances the word before it (`me_adm`, `me_step`), and sequences the
multiplications through any rows that fix and write those words (`me_chainV`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gModExpIdealLoaded`: the words of the multiplication loop

Multiplication `m` reads exponent window `m` and updates both registers; after `r` of them the
registers hold the two halves of the production `stateN … r`, the source's `geModState`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open GEWordContract
open Matrix
open FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue (stateN stepN mulPN mulWN step_words
  state_zero_words state_bound)

section MEWords

/-- the packed state after `r` multiplications, from the words read from `z` -/
def meSN (T : Nat → Nat) (bits pb wb xw nM wE wM nW tSize r z : Nat) : Nat :=
  stateN bits wE wM (getRegN z pb bits) (getRegN z wb bits) (getRegN z xw (nM * wE)) nW tSize T r

/-- the word before multiplication `r` -/
def meStN (T : Nat → Nat) (bits pb wb az nZ ctrl cb nR xw nM wE wM nW tSize r z : Nat) : Nat :=
  setRegN (setRegN (maPreN bits pb wb az nZ ctrl cb nR z) pb bits
    (meSN T bits pb wb xw nM wE wM nW tSize r z % 2 ^ bits)) wb bits
    (meSN T bits pb wb xw nM wE wM nW tSize r z / 2 ^ bits)

def meQN (T : Nat → Nat) (bits pb wb az nZ ctrl xw nM wE wM nW tSize z : Nat) : Nat :=
  setRegN (setRegN (maClrN bits pb wb az nZ ctrl z) pb bits
    (meSN T bits pb wb xw nM wE wM nW tSize nM z % 2 ^ bits)) wb bits
    (meSN T bits pb wb xw nM wE wM nW tSize nM z / 2 ^ bits)

structure MELay (dim W bits pb wb az xw nM nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hb : 0 < bits
  hnwr : nW * wM ≤ 2 * bits + 1
  hpw : pb + (2 * bits + 1) ≤ wb
  hwz : wb + (2 * bits + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ xw
  hxc : xw + nM * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + nM * (2 * nW * laM (wE + wM) W) ≤ dim

variable {dim W bits pb wb az xw nM nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

theorem me_get (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (r z : Nat) :
    getRegN (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw
      nM wE wM nW tSize r z) pb bits = meSN T bits pb wb xw nM wE wM nW tSize r z % 2 ^ bits ∧
    getRegN (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw
      nM wE wM nW tSize r z) wb bits = meSN T bits pb wb xw nM wE wM nW tSize r z / 2 ^ bits ∧
    ∀ m, m < nM → getRegN (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)) xw nM wE wM nW tSize r z) (xw + m * wE) wE =
        (getRegN z xw (nM * wE) >>> (m * wE)) % 2 ^ wE := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd⟩ := G
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · unfold meStN
    rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same, Nat.mod_mod]
  · unfold meStN
    rw [getRegN_setRegN_same, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bits)]
    exact state_bound bits wE wM _ _ _ nW tSize r T (getRegN_lt _ _ _) (getRegN_lt _ _ _)
  · have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
    have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
    rw [getRegN_congr (y := z) (fun j hj ↦ by
      simp (disch := omega) only [meStN, maPreN, maClrN, testBit_setRegN_out])]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_getRegN]
    by_cases hi : i < wE
    · rw [decide_eq_true hi, decide_eq_true (show m * wE + i < nM * wE by omega), Bool.true_and,
        Bool.true_and, Bool.true_and, Nat.add_assoc]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- multiplication `m` takes the word before it to the word before `m + 1` -/
theorem me_step (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM)
    (z : Nat) :
    setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (xw + m * wE) m nW tSize wE wM
      (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize m z)) (cb + m * (2 * nW * laM (wE + wM) W))
      (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
        (cb + m * (2 * nW * laM (wE + wM) W))) 0 =
      meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize (m + 1) z := by
  obtain ⟨h1, h2, h3⟩ := me_get (T := T) (tSize := tSize) G m z
  have hs := step_words bits wE wM (meSN T bits pb wb xw nM wE wM nW tSize m z)
    (getRegN z xw (nM * wE)) m nW tSize T
  have e1 : meSN T bits pb wb xw nM wE wM nW tSize (m + 1) z =
      stepN bits wE wM (meSN T bits pb wb xw nM wE wM nW tSize m z) (getRegN z xw (nM * wE)) m nW
        tSize T := rfl
  unfold mulQN
  rw [h1, h2, h3 m hm, ← hs.1, ← hs.2]
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  unfold meStN
  rw [e1]
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + bits) ∨ (wb ≤ q ∧ q < wb + bits) ∨
      (pb + bits ≤ q ∧ q < pb + bits + (bits + 1)) ∨
      (wb + bits ≤ q ∧ q < wb + bits + (bits + 1)) ∨ (az ≤ q ∧ q < az + nW * lwS wE wM) ∨
      q = ctrl ∨ (cb + m * (2 * nW * laM (wE + wM) W) ≤ q ∧
        q < cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + bits + (bits + 1) ≤ q) ∧ (q < wb ∨ wb + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + nW * lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + m * (2 * nW * laM (wE + wM) W) ∨
          cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit, Nat.sub_self]

/-- multiplication `m` admits the word before it -/
theorem me_adm (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM)
    (z : Nat) :
    maPreN bits pb wb az (nW * lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
      (2 * nW * laM (wE + wM) W)
      (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize m z) =
      meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize m z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + bits) ∨ (wb ≤ q ∧ q < wb + bits) ∨
      (pb + bits ≤ q ∧ q < pb + bits + (bits + 1)) ∨
      (wb + bits ≤ q ∧ q < wb + bits + (bits + 1)) ∨ (az ≤ q ∧ q < az + nW * lwS wE wM) ∨
      q = ctrl ∨ (cb + m * (2 * nW * laM (wE + wM) W) ≤ q ∧
        q < cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + bits + (bits + 1) ≤ q) ∧ (q < wb ∨ wb + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + nW * lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + m * (2 * nW * laM (wE + wM) W) ∨
          cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [meStN, maPreN, maClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit, Nat.sub_self]

theorem me_lt (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (r : Nat) {z : Nat}
    (hz : z < 2 ^ dim) :
    meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize r z < 2 ^ dim := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  unfold meStN maPreN maClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

theorem me_fI (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (m : Nat) :
    BandFrame (maPreN bits pb wb az (nW * lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
      (2 * nW * laM (wE + wM) W)) cb (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  exact ((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem me_fO (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM) :
    BandFrame (fun x ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (xw + m * wE) m nW
      tSize wE wM x) (cb + m * (2 * nW * laM (wE + wM) W))
      (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
        (cb + m * (2 * nW * laM (wE + wM) W))) 0) cb (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
  unfold mulQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on (bandFrame_setRegN_on ?_ pb bits _
    (Or.inl (by omega)) ?_) wb bits _ (Or.inl (by omega)) ?_) _ _ (fun _ ↦ 0) (Or.inr le_rfl)
    (fun _ _ _ ↦ rfl)
  · unfold maClrN
    exact (((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))
  · intro x y hxy
    beta_reduce
    rw [getRegN_congr (fun j hj ↦ hxy (pb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (wb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (xw + m * wE + j) (Or.inl (by omega)))]
  · intro x y hxy
    beta_reduce
    rw [getRegN_congr (fun j hj ↦ hxy (pb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (wb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (xw + m * wE + j) (Or.inl (by omega)))]

theorem me_st0 (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (z : Nat) :
    meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize 0 z =
      maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  obtain ⟨h0, h1⟩ := state_zero_words bits wE wM (getRegN z pb bits) (getRegN z wb bits)
    (getRegN z xw (nM * wE)) nW tSize T (getRegN_lt _ _ _)
  unfold meStN meSN
  rw [h0, h1]
  rw [setRegN_self (fun S hS ↦ by
    rw [testBit_getRegN, decide_eq_true hS, Bool.true_and]
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_out])]
  exact setRegN_self (fun S hS ↦ by
    rw [testBit_getRegN, decide_eq_true hS, Bool.true_and]
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_out])

theorem me_final (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (z : Nat) :
    meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize nM z =
      setRegN (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize z) cb
        (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0 := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hxc, hcc, hcbd⟩ := G
  unfold meStN meQN maPreN
  rw [Nat.add_sub_cancel_left, setRegN_comm (b := cb) (b' := pb) (Or.inr (by omega)),
    setRegN_comm (b := cb) (b' := wb) (Or.inr (by omega))]

/-- the multiplications in sequence, each read through any row that fixes the word before it
and writes the word after it, on inputs precomposed with `v` -/
theorem me_chainV (G : MELay dim W bits pb wb az xw nM nW wE wM ctrl cb) (C : Nat → BaseCom dim)
    (inp out : Nat → Nat → Nat)
    (hC : ∀ m, m < nM → MargAction (C m) (inp m)
      (restWires dim (gapWires dim (cb + m * (2 * nW * laM (wE + wM) W))
        (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W))) (out m))
    (hI : ∀ m, m < nM → BandFrame (inp m) cb (cb + m * (2 * nW * laM (wE + wM) W)))
    (hO : ∀ m, m < nM → BandFrame (out m) cb (cb + m * (2 * nW * laM (wE + wM) W)))
    (hR : ∀ m, m < nM → ∀ x, x < 2 ^ dim → inp m x = x → ∀ q,
      cb + m * (2 * nW * laM (wE + wM) W) ≤ q →
      q < cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W →
      (out m x).testBit q = false)
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix : ∀ m, m < nM → ∀ z,
      inp m (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw
        nM wE wM nW tSize m (v z)) =
      meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize m (v z))
    (hstep : ∀ m, m < nM → ∀ z,
      out m (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw
        nM wE wM nW tSize m (v z)) =
      meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize (m + 1) (v z))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + nM * (2 * nW * laM (wE + wM) W))))
      (c_eval ((List.range nM).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip)
        (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
          (nM * (2 * nW * laM (wE + wM) W)) (v z)) α *
          (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
            (nM * (2 * nW * laM (wE + wM) W)) (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW
          tSize (v z)) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW
          tSize (v z)) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) α)ᴴ := by
  have h0 : (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)) (v z)) =
      (fun z ↦ meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
        xw nM wE wM nW tSize 0 (v z)) :=
    funext (fun z ↦ (me_st0 G (v z)).symm)
  have hn : (fun z ↦ setRegN (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize
      (v z)) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) =
      (fun z ↦ meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
        xw nM wE wM nW tSize nM (v z)) :=
    funext (fun z ↦ (me_final G (v z)).symm)
  rw [h0, hn]
  exact margLoop C inp out (fun r z ↦ meStN T bits pb wb az (nW * lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)) xw nM wE wM nW tSize r (v z)) nM G.hcbd hC hI hO hR
    (fun m hm z hz ↦ ⟨me_lt G m (hv z hz), hfix m hm z⟩) (fun m hm z ↦ (hstep m hm z).symm) α

#verify_clean me_chainV
#verify_clean me_step

end MEWords

end GEFullStatePilot
