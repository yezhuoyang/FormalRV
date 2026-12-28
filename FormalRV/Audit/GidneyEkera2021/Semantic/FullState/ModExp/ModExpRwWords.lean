import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords

/-!
# The words of the runway modular-exponentiation loop

This module defines the words of the multiplication loop of the runway `gModExpIdealLoaded`.
Multiplication `m` reads exponent window `m` and updates both registers; after `r` of them the
registers hold the two halves of the source define `rwModState` at `r` (`reSN`, `reStN`, layout
`RELay`). It proves that each multiplication admits and advances the word before it (`re_adm`,
`re_step`), and sequences the multiplications by `margLoop` (`re_chain`).
-/

set_option autoImplicit false

/-! ## `gModExpIdealLoaded` with runways: the words of the multiplication loop

Multiplication `m` reads exponent window `m` and updates both registers; after `r` of them the
registers hold the two halves of the source define `rwModState` at `r`. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The state (the source defines `rwModStep`, `rwModState`) -/

section RState

variable (T : Nat → Nat) (P g L wE wM : Nat)

theorem rs_bound (x y e nW tSize r : Nat) (hx : x < 2 ^ (P * L)) (hy : y < 2 ^ (P * L)) :
    rsStateN T P g L wE wM x y e nW tSize r < 2 ^ (P * L) * 2 ^ (P * L) := by
  cases r with
  | zero => simp only [rsStateN]; nlinarith [Nat.two_pow_pos (P * L)]
  | succ r =>
      simp only [rsStateN, rsStepN]
      obtain ⟨hp, hw⟩ := rm_bounds T P g L wE wM
        (rsStateN T P g L wE wM x y e nW tSize r % 2 ^ (P * L))
        (rsStateN T P g L wE wM x y e nW tSize r / 2 ^ (P * L))
        ((e >>> (r * wE)) % 2 ^ wE) r nW tSize
      nlinarith [Nat.two_pow_pos (P * L)]

theorem rs_step_words (s e m nW tSize : Nat) :
    rsStepN T P g L wE wM s e m nW tSize % 2 ^ (P * L) =
      rmPN T P g L wE wM (s % 2 ^ (P * L)) (s / 2 ^ (P * L)) ((e >>> (m * wE)) % 2 ^ wE) m nW
        tSize ∧
    rsStepN T P g L wE wM s e m nW tSize / 2 ^ (P * L) =
      rmWN T P g L wE wM (s % 2 ^ (P * L)) (s / 2 ^ (P * L)) ((e >>> (m * wE)) % 2 ^ wE) m nW
        tSize := by
  obtain ⟨hp, _⟩ := rm_bounds T P g L wE wM (s % 2 ^ (P * L)) (s / 2 ^ (P * L))
    ((e >>> (m * wE)) % 2 ^ wE) m nW tSize
  constructor
  · simp only [rsStepN, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hp]
  · rw [rsStepN, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp,
      Nat.zero_add]

theorem rs_zero_words (x y e nW tSize : Nat) (hx : x < 2 ^ (P * L)) :
    rsStateN T P g L wE wM x y e nW tSize 0 % 2 ^ (P * L) = x ∧
      rsStateN T P g L wE wM x y e nW tSize 0 / 2 ^ (P * L) = y := by
  constructor
  · simp only [rsStateN, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hx]
  · rw [rsStateN, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx,
      Nat.zero_add]

end RState

/-! ### The loop's words -/

section REWords

/-- the packed state after `r` multiplications, from the words read from `z` -/
def reSN (T : Nat → Nat) (P g L pb wb xw nM wE wM nW tSize r z : Nat) : Nat :=
  rsStateN T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L))
    (getRegN z xw (nM * wE)) nW tSize r

/-- the word before multiplication `r` -/
def reStN (T : Nat → Nat) (P g L pb wb ob az nZ ctrl cb nR xw nM wE wM nW tSize r z : Nat) :
    Nat :=
  setRegN (setRegN (mrPreN P L pb wb ob az nZ ctrl cb nR z) pb (P * L)
    (reSN T P g L pb wb xw nM wE wM nW tSize r z % 2 ^ (P * L))) wb (P * L)
    (reSN T P g L pb wb xw nM wE wM nW tSize r z / 2 ^ (P * L))

def reQN (T : Nat → Nat) (P g L pb wb ob az nZ ctrl xw nM wE wM nW tSize z : Nat) : Nat :=
  setRegN (setRegN (mrClrN P L pb wb ob az nZ ctrl z) pb (P * L)
    (reSN T P g L pb wb xw nM wE wM nW tSize nM z % 2 ^ (P * L))) wb (P * L)
    (reSN T P g L pb wb xw nM wE wM nW tSize nM z / 2 ^ (P * L))

structure RELay (dim W P L pb wb ob az xw nM nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hP : 0 < P
  hpw : pb + P * (L + 1) ≤ wb
  hwo : wb + P * (L + 1) ≤ ob
  hoz : ob + P * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ xw
  hxc : xw + nM * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + nM * (2 * nW * laM (wE + wM) W) ≤ dim

variable {dim W P g L pb wb ob az xw nM nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

theorem re_get (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (r z : Nat) :
    getRegN (reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
      xw nM wE wM nW tSize r z) pb (P * L) =
        reSN T P g L pb wb xw nM wE wM nW tSize r z % 2 ^ (P * L) ∧
    getRegN (reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
      xw nM wE wM nW tSize r z) wb (P * L) =
        reSN T P g L pb wb xw nM wE wM nW tSize r z / 2 ^ (P * L) ∧
    ∀ m, m < nM → getRegN (reStN T P g L pb wb ob az (lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)) xw nM wE wM nW tSize r z) (xw + m * wE) wE =
        (getRegN z xw (nM * wE) >>> (m * wE)) % 2 ^ wE := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · unfold reStN
    rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same, Nat.mod_mod]
  · unfold reStN
    rw [getRegN_setRegN_same, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact rs_bound T P g L wE wM _ _ _ nW tSize r (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.mod_lt _ (Nat.two_pow_pos _))
  · have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
    have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
    rw [getRegN_congr (y := z) (fun j hj ↦ by
      simp (disch := omega) only [reStN, mrPreN, mrClrN, testBit_setRegN_out])]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_getRegN]
    by_cases hi : i < wE
    · rw [decide_eq_true hi, decide_eq_true (show m * wE + i < nM * wE by omega), Bool.true_and,
        Bool.true_and, Bool.true_and, Nat.add_assoc]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- multiplication `m` takes the word before it to the word before `m + 1` -/
theorem re_step (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM)
    (z : Nat) :
    setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (xw + m * wE) m nW tSize wE wM
      (reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM
        wE wM nW tSize m z)) (cb + m * (2 * nW * laM (wE + wM) W))
      (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
        (cb + m * (2 * nW * laM (wE + wM) W))) 0 =
      reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize (m + 1) z := by
  obtain ⟨h1, h2, h3⟩ := re_get (T := T) (g := g) (tSize := tSize) G m z
  have hs := rs_step_words T P g L wE wM (reSN T P g L pb wb xw nM wE wM nW tSize m z)
    (getRegN z xw (nM * wE)) m nW tSize
  have e1 : reSN T P g L pb wb xw nM wE wM nW tSize (m + 1) z =
      rsStepN T P g L wE wM (reSN T P g L pb wb xw nM wE wM nW tSize m z)
        (getRegN z xw (nM * wE)) m nW tSize := rfl
  unfold rmQN
  rw [h1, h2, h3 m hm, ← hs.1, ← hs.2]
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  unfold reStN
  rw [e1]
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + P * L) ∨ (wb ≤ q ∧ q < wb + P * L) ∨
      (pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨
      q = ctrl ∨ (cb + m * (2 * nW * laM (wE + wM) W) ≤ q ∧
        q < cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + P * L + P ≤ q) ∧ (q < wb ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + m * (2 * nW * laM (wE + wM) W) ∨
          cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit]

/-- multiplication `m` admits the word before it -/
theorem re_adm (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM)
    (z : Nat) :
    mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
      (2 * nW * laM (wE + wM) W)
      (reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM
        wE wM nW tSize m z) =
      reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize m z := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + P * L) ∨ (wb ≤ q ∧ q < wb + P * L) ∨
      (pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨
      q = ctrl ∨ (cb + m * (2 * nW * laM (wE + wM) W) ≤ q ∧
        q < cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + P * L + P ≤ q) ∧ (q < wb ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + m * (2 * nW * laM (wE + wM) W) ∨
          cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [reStN, mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit]

theorem re_lt (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (r : Nat) {z : Nat}
    (hz : z < 2 ^ dim) :
    reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize r z < 2 ^ dim := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  unfold reStN mrPreN mrClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt
    (setRegN_lt hz (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    (by omega)) (by omega)

theorem re_fI (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (m : Nat) :
    BandFrame (mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
      (2 * nW * laM (wE + wM) W)) cb (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  exact (((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem re_fO (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) {m : Nat} (hm : m < nM) :
    BandFrame (fun x ↦ setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (xw + m * wE) m nW
      tSize wE wM x) (cb + m * (2 * nW * laM (wE + wM) W))
      (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
        (cb + m * (2 * nW * laM (wE + wM) W))) 0) cb (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
  unfold rmQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on (bandFrame_setRegN_on ?_ pb (P * L) _
    (Or.inl (by omega)) ?_) wb (P * L) _ (Or.inl (by omega)) ?_) _ _ (fun _ ↦ 0) (Or.inr le_rfl)
    (fun _ _ _ ↦ rfl)
  · unfold mrClrN
    exact ((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))
  · intro x y hxy
    rw [getRegN_congr (fun j hj ↦ hxy (pb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (wb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (xw + m * wE + j) (Or.inl (by omega)))]
  · intro x y hxy
    rw [getRegN_congr (fun j hj ↦ hxy (pb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (wb + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (xw + m * wE + j) (Or.inl (by omega)))]

theorem re_st0 (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (z : Nat) :
    reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize 0 z =
      mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) z := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  obtain ⟨h0, h1⟩ := rs_zero_words T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L))
    (getRegN z xw (nM * wE)) nW tSize (Nat.mod_lt _ (Nat.two_pow_pos _))
  unfold reStN reSN
  rw [h0, h1]
  rw [setRegN_self (fun S hS ↦ by
    rw [testBit_getRegN, decide_eq_true hS, Bool.true_and]
    simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_out])]
  exact setRegN_self (fun S hS ↦ by
    rw [testBit_getRegN, decide_eq_true hS, Bool.true_and]
    simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_out])

theorem re_final (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (z : Nat) :
    reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
      wM nW tSize nM z =
      setRegN (reQN T P g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW tSize z) cb
        (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0 := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hxc, hcc, hcbd⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  unfold reStN reQN mrPreN
  rw [Nat.add_sub_cancel_left, setRegN_comm (b := cb) (b' := pb) (Or.inr (by omega)),
    setRegN_comm (b := cb) (b' := wb) (Or.inr (by omega))]

/-- the multiplications in sequence, by `margLoop` -/
theorem re_chain (G : RELay dim W P L pb wb ob az xw nM nW wE wM ctrl cb) (C : Nat → BaseCom dim)
    (hC : ∀ m, m < nM → MargAction (C m)
      (mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
        (2 * nW * laM (wE + wM) W))
      (restWires dim (gapWires dim (cb + m * (2 * nW * laM (wE + wM) W))
        (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W)))
      (fun x ↦ setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (xw + m * wE) m nW tSize wE
        wM x) (cb + m * (2 * nW * laM (wE + wM) W))
        (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
          (cb + m * (2 * nW * laM (wE + wM) W))) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + nM * (2 * nW * laM (wE + wM) W))))
      (c_eval ((List.range nM).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip)
        (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb
          (nM * (2 * nW * laM (wE + wM) W))) α *
          (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb
            (nM * (2 * nW * laM (wE + wM) W))) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (reQN T P g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW
          tSize z) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (reQN T P g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW
          tSize z) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) α)ᴴ := by
  have h0 : mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) =
      (fun z ↦ reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
        xw nM wE wM nW tSize 0 z) :=
    funext (fun z ↦ (re_st0 G z).symm)
  have hn : (fun z ↦ setRegN (reQN T P g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW tSize
      z) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) =
      (fun z ↦ reStN T P g L pb wb ob az (lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
        xw nM wE wM nW tSize nM z) :=
    funext (fun z ↦ (re_final G z).symm)
  rw [h0, hn]
  exact margLoop C _ _ (fun r z ↦ reStN T P g L pb wb ob az (lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)) xw nM wE wM nW tSize r z) nM G.hcbd hC
    (fun m _ ↦ re_fI G m) (fun m hm ↦ re_fO G hm)
    (fun m hm x _ _ w h1 h2 ↦ by
      show (setRegN _ (cb + m * (2 * nW * laM (wE + wM) W)) _ 0).testBit w = false
      rw [testBit_setRegN_in h1 (by omega), Nat.zero_testBit])
    (fun m hm z hz ↦ ⟨re_lt G m hz, re_adm G hm z⟩) (fun m hm z ↦ (re_step G hm z).symm) α

end REWords

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.re_step
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.re_adm
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.re_chain
