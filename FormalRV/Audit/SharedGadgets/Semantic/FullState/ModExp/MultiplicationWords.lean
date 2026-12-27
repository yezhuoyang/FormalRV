import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddWords
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# The words of the two passes of `gMultiplicationRwLoaded`

This module defines the words of the multiplication's two passes. Pass `0` adds into the register that
`(m + 0 + 1) % 2` selects and pass `1` into the other one, reading the register pass `0` wrote; the
source's `geMulP` and `geMulW` name the two results by the parity of `m` (`mulX1`, `mulQN`, layout
`MulLay`). It proves that each pass admits the word it receives (`mul_adm0`, `mul_adm1`), that after both
passes the registers hold `geMulP` and `geMulW` (`mul_final`), and composes the passes through any rows
that fix and write those words (`mul_chainV`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gMultiplicationRwLoaded`: the words of the two passes

Pass `0` adds into the register `(m + 0 + 1) % 2` selects, pass `1` into the other one, reading
the register pass `0` wrote. The source's `geMulP`/`geMulW` name the two results by the parity of
`m`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open GEWordContract
open Matrix
open FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue (mulPN mulWN updateN)

section MulWords

def mulQN (T : Nat → Nat) (bits pb wb az nZ ctrl eW m nW tSize wE wM z : Nat) : Nat :=
  setRegN (setRegN (maClrN bits pb wb az nZ ctrl z) pb bits
      (mulPN bits wE wM (getRegN z pb bits) (getRegN z wb bits) (getRegN z eW wE) m nW tSize T))
    wb bits (mulWN bits wE wM (getRegN z pb bits) (getRegN z wb bits) (getRegN z eW wE) m nW
      tSize T)

/-- after pass `0`, its records forgotten -/
def mulX1 (T : Nat → Nat) (bits pb wb tg sr az nZ ctrl cb M eW m nW tSize wE wM z : Nat) : Nat :=
  setRegN (maQN T bits pb wb tg sr az nZ ctrl eW m 0 nW tSize wE wM
    (maPreN bits pb wb az nZ ctrl cb (2 * nW * M) z)) cb (cb + nW * M - cb) 0

/-- the layout: pass `0`'s target and source by the parity of `m` -/
structure MulLay (dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hb : 0 < bits
  hnwr : nW * wM ≤ 2 * bits + 1
  hpw : pb + (2 * bits + 1) ≤ wb
  hwz : wb + (2 * bits + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + 2 * nW * laM (wE + wM) W ≤ dim
  hpar : (m % 2 = 0 ∧ tg = wb ∧ sr = pb) ∨ (m % 2 = 1 ∧ tg = pb ∧ sr = wb)

variable {dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

theorem mul_adm0 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z) =
      maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb + bits ≤ q ∧ q < pb + bits + (bits + 1)) ∨
      (wb + bits ≤ q ∧ q < wb + bits + (bits + 1)) ∨ (az ≤ q ∧ q < az + nW * lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb + bits ∨ pb + bits + (bits + 1) ≤ q) ∧ (q < wb + bits ∨ wb + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + nW * lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h <;>
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit, Nat.sub_self]

theorem mul_lt0 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z < 2 ^ dim := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  unfold maPreN maClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega))
    (by omega)) (by omega)) (by omega)

theorem mul_lt1 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
      tSize wE wM z < 2 ^ dim := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  unfold mulX1 maQN maClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (mul_lt0 G hz)
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

/-- the data registers and the exponent window survive the clears -/
theorem mul_pre_get (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) (z : Nat)
    {r n : Nat} (hr : (r = pb ∧ n = bits) ∨ (r = wb ∧ n = bits) ∨ (r = eb + ew * wE ∧ n = wE)) :
    getRegN (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z) r n =
      getRegN z r n := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact getRegN_congr (fun j hj ↦ by
    simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_out])

theorem mul_x1_get (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    getRegN (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE)
      m nW tSize wE wM z) sr bits = getRegN z sr bits ∧
    getRegN (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE)
      m nW tSize wE wM z) (eb + ew * wE) wE = getRegN z (eb + ew * wE) wE ∧
    getRegN (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE)
      m nW tSize wE wM z) tg bits =
      (getRegN z tg bits + maPS T m 0 nW tSize wE wM (getRegN z sr bits)
        (getRegN z (eb + ew * wE) wE) nW) % 2 ^ bits := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  have hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb) := by
    rcases hpar with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hsr := mul_pre_get G z (r := sr) (n := bits) (by omega)
  have htg := mul_pre_get G z (r := tg) (n := bits) (by omega)
  have heW := mul_pre_get G z (r := eb + ew * wE) (n := wE) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsr]
    exact getRegN_congr (fun j hj ↦ by
      simp (disch := omega) only [mulX1, maQN, maClrN, testBit_setRegN_out])
  · rw [← heW]
    exact getRegN_congr (fun j hj ↦ by
      simp (disch := omega) only [mulX1, maQN, maClrN, testBit_setRegN_out])
  · unfold mulX1 maQN maAccN
    rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same, Nat.mod_mod, hsr, htg, heW]

theorem mul_adm1 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    maPreN bits pb wb az (nW * lwS wE wM) ctrl (cb + nW * laM (wE + wM) W) (nW * laM (wE + wM) W)
      (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z) =
      mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb + bits ≤ q ∧ q < pb + bits + (bits + 1)) ∨
      (wb + bits ≤ q ∧ q < wb + bits + (bits + 1)) ∨ (az ≤ q ∧ q < az + nW * lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      (pb ≤ q ∧ q < pb + bits) ∨ (wb ≤ q ∧ q < wb + bits) ∨
      ((q < pb ∨ pb + bits + (bits + 1) ≤ q) ∧ (q < wb ∨ wb + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + nW * lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hpar with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases hr with h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [mulX1, maQN, maPreN, maClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, Nat.sub_self]

theorem mul_fI1 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) :
    BandFrame (maPreN bits pb wb az (nW * lwS wE wM) ctrl (cb + nW * laM (wE + wM) W)
      (nW * laM (wE + wM) W)) cb (cb + nW * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  exact ((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem mul_fO1 (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) :
    BandFrame (fun x ↦ setRegN (maQN T bits pb wb sr tg az (nW * lwS wE wM) ctrl (eb + ew * wE) m 1
      nW tSize wE wM x) (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0) cb
      (cb + nW * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  have hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb) := by
    rcases hpar with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  unfold maQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on ?_ sr bits _ (Or.inl (by omega)) ?_)
    _ _ (fun _ ↦ 0) (Or.inr le_rfl) (fun _ _ _ ↦ rfl)
  · unfold maClrN
    exact (((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))
  · intro x y hxy
    beta_reduce
    unfold maAccN
    rw [getRegN_congr (fun j hj ↦ hxy (sr + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (tg + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (eb + ew * wE + j) (Or.inl (by omega)))]

/-- after both passes: the two registers hold `geMulP` and `geMulW` -/
theorem mul_final (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    setRegN (maQN T bits pb wb sr tg az (nW * lwS wE wM) ctrl (eb + ew * wE) m 1 nW tSize wE wM
      (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z)) (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0 =
      setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM z) cb
        (cb + 2 * nW * laM (wE + wM) W - cb) 0 := by
  obtain ⟨hs, he, ht⟩ := mul_x1_get (T := T) (tSize := tSize) G z
  have hsr := mul_pre_get G z (r := sr) (n := bits) (by
    rcases G.hpar with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega)
  have htg := mul_pre_get G z (r := tg) (n := bits) (by
    rcases G.hpar with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega)
  have heW := mul_pre_get G z (r := eb + ew * wE) (n := wE) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  unfold maQN maAccN
  rw [hs, he, ht]
  unfold mulX1 maQN maAccN
  rw [hsr, htg, heW]
  have ⟨hwE, hwM, hb, hnwr, hpw, hwz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  unfold mulQN mulPN mulWN updateN
  simp only [maPS_full]
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + bits) ∨ (wb ≤ q ∧ q < wb + bits) ∨
      (pb + bits ≤ q ∧ q < pb + bits + (bits + 1)) ∨
      (wb + bits ≤ q ∧ q < wb + bits + (bits + 1)) ∨ (az ≤ q ∧ q < az + nW * lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + bits + (bits + 1) ≤ q) ∧ (q < wb ∨ wb + bits + (bits + 1) ≤ q) ∧
        (q < az ∨ az + nW * lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hpar with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  · rw [ite_eq_left hm, ite_eq_left hm]
    rcases hr with h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_in, testBit_setRegN_out,
        Nat.zero_testBit, Nat.sub_self]
  · have hm' : ¬ m % 2 = 0 := by omega
    rw [ite_eq_right hm', ite_eq_right hm']
    rcases hr with h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_in, testBit_setRegN_out,
        Nat.zero_testBit, Nat.sub_self]

/-- the two passes, each read through any row that fixes the word before it and writes the
word after it, on inputs precomposed with `v` -/
theorem mul_chainV (G : MulLay dim W bits pb wb tg sr az eb ew m nW wE wM ctrl cb)
    (C0 C1 : BaseCom dim) (inp0 g0 inp1 g1 : Nat → Nat)
    (h0 : MargAction C0 inp0 (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W))) g0)
    (h1 : MargAction C1 inp1 (restWires dim (gapWires dim (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W))) g1)
    (hI1 : BandFrame inp1 cb (cb + nW * laM (wE + wM) W))
    (hO1 : BandFrame g1 cb (cb + nW * laM (wE + wM) W))
    (hR1 : ∀ x, x < 2 ^ dim → inp1 x = x → ∀ q, cb + nW * laM (wE + wM) W ≤ q →
      q < cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W → (g1 x).testBit q = false)
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix0 : ∀ z, inp0 (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
      (2 * nW * laM (wE + wM) W) (v z)) =
      maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) (v z))
    (hout0 : ∀ z, g0 (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
      (2 * nW * laM (wE + wM) W) (v z)) =
      mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM (v z))
    (hfix1 : ∀ z, inp1 (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM (v z)) =
      mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM (v z))
    (hout1 : ∀ z, g1 (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM (v z)) =
      setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM (v z))
        cb (cb + 2 * nW * laM (wE + wM) W - cb) 0)
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
      (c_eval (Com.useq C0 C1)
        (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
          (2 * nW * laM (wE + wM) W) (v z)) α *
          (wordKet dim (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
            (2 * nW * laM (wE + wM) W) (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m
          nW tSize wE wM (v z)) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE)
          m nW tSize wE wM (v z)) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) α)ᴴ := by
  have hcbd := G.hcbd
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  have hR0 : ∀ q ∈ restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)),
      cb ≤ q ∧ q < cb + nW * laM (wE + wM) W := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have hR1' : ∀ q ∈ restWires dim (gapWires dim (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W)),
      cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W :=
    fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have s0 := h0.on_wordKet (gapRest_lt (by omega))
    (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) (v z)) α
    (fun z hz ↦ ⟨mul_lt0 G (hv z hz), hfix0 z⟩) (fun z _ q hq ↦ by
      have := hR0 q hq
      rw [hout0 z]
      simp (disch := omega) only [mulX1, testBit_setRegN_in, Nat.zero_testBit])
  rw [show (fun z ↦ g0 (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
      (v z))) = (fun z ↦ mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
        (eb + ew * wE) m nW tSize wE wM (v z)) from funext hout0] at s0
  have hρ0 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C0 _ (wordKet_posSemidef dim
    (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) (v z)) α)
  have s1 := h1.afterS (fun x ↦ inp1 x = x) (gapRest_lt (by omega)) (gapRest_lt (by omega))
    (fun q hq ↦ hI1.setFrame (hR0 q hq).1 (hR0 q hq).2) (fun _ _ hx ↦ hx)
    (fun x _ _ q hq ↦ hO1.1 x q (hR0 q hq).1 (hR0 q hq).2)
    (fun x _ _ ↦ hO1.clr _ hR0 x)
    (fun x hx hxi q hq ↦ hR1 x hx hxi q (hR1' q hq).1 (hR1' q hq).2)
    _ hρ0 α (fun z ↦ mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM (v z)) (fun z hz ↦ ⟨mul_lt1 G (hv z hz), hfix1 z⟩) s0
  have hfun : (fun z ↦ g1 (mulX1 T bits pb wb tg sr az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM (v z))) =
      (fun z ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE
        wM (v z)) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) :=
    funext hout1
  rw [c_eval_useq, show restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)) =
      restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W)) by
    rw [e2, Nat.add_assoc],
    forgetRest_perm dim (gapRest_split2 (a := cb) (b := cb + nW * laM (wE + wM) W)
      (c := cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W) (by omega) (by omega) (by omega)),
    s1, hfun]

#verify_clean mul_chainV
#verify_clean mul_final

end MulWords

end GEFullStatePilot
