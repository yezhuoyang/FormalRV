import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwCall2
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords

/-!
# The words of the two passes of a runway multiplication

This module defines the words of `gMultiplicationRwLoaded`'s two passes. Pass `0` adds into the register
that `(m + 1) % 2` selects and pass `1` into the other one, reading the register pass `0` wrote; the
source defines `rwMulP` and `rwMulW` name the two results by the parity of `m` (layout `RMLay`). It
proves that each pass admits the word it receives (`rm_adm0`, `rm_adm1`), that after both passes the two
registers hold `rwMulP` and `rwMulW` (`rm_final`), and composes the passes (`rm_chain`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gMultiplicationRwLoaded` with runways: the words of the two passes

Pass `0` adds into the register `(m + 1) % 2` selects, pass `1` into the other one, reading the
register pass `0` wrote. The source defines `rwMulP`/`rwMulW` name the two results by the parity
of `m`. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open GEFullStatePilot GEWordContract
open Matrix
open scoped ComplexOrder

section RMWords

def rmQN (T : Nat → Nat) (P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z : Nat) : Nat :=
  setRegN (setRegN (mrClrN P L pb wb ob az nZ ctrl z) pb (P * L)
      (rmPN T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L)) (getRegN z eW wE) m nW
        tSize))
    wb (P * L) (rmWN T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L))
      (getRegN z eW wE) m nW tSize)

/-- The loaded multiplication's output word changes only its two arithmetic registers and
workspace. In particular, it preserves separate readout records for every lookup table. -/
theorem rmQN_testBit_out {T : Nat → Nat}
    {P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z q : Nat}
    (hp : q < pb ∨ pb + P * (L + 1) ≤ q)
    (hw : q < wb ∨ wb + P * (L + 1) ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl) :
    (rmQN T P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z).testBit q =
      z.testBit q := by
  have hwidth : P * (L + 1) = P * L + P := by ring
  rw [rmQN, testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]
  exact mrClrN_testBit_out (by omega) (by omega) ho ha hc

/-- Multiplication neither reads nor writes a band separate from its arithmetic registers,
workspace, control and exponent window. This allows earlier arithmetic records to be
forgotten through the existing marginal sequencing rule. -/
theorem bandFrame_rmQN {T : Nat → Nat}
    {P g L pb wb ob az nZ ctrl eW m nW tSize wE wM lo hi : Nat}
    (hp : pb + P * (L + 1) ≤ lo ∨ hi ≤ pb)
    (hw : wb + P * (L + 1) ≤ lo ∨ hi ≤ wb)
    (ho : ob + P * (L + 1) ≤ lo ∨ hi ≤ ob)
    (ha : az + nZ ≤ lo ∨ hi ≤ az) (hc : ctrl + 1 ≤ lo ∨ hi ≤ ctrl)
    (he : eW + wE ≤ lo ∨ hi ≤ eW) :
    BandFrame (rmQN T P g L pb wb ob az nZ ctrl eW m nW tSize wE wM) lo hi := by
  have hwidth : P * (L + 1) = P * L + P := by ring
  have reads (x y : Nat)
      (hxy : ∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) :
      getRegN x pb (P * L) = getRegN y pb (P * L) ∧
      getRegN x wb (P * L) = getRegN y wb (P * L) ∧
      getRegN x eW wE = getRegN y eW wE :=
    ⟨getRegN_congr (fun j hj ↦ hxy _ (by omega)),
      getRegN_congr (fun j hj ↦ hxy _ (by omega)),
      getRegN_congr (fun j hj ↦ hxy _ (by omega))⟩
  unfold rmQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on
    (bandFrame_mrClrN (by omega) (by omega) ho ha hc) pb (P * L) _ (by omega) ?_)
    wb (P * L) _ (by omega) ?_
  all_goals
    intro x y hxy
    obtain ⟨hp', hw', he'⟩ := reads x y hxy
    simp only [hp', hw', he']

/-- After its arithmetic records are forgotten, multiplication restores all workspace
conditions of the next input. The next disjoint record band need only have been zero. -/
theorem rmQN_next_admission {T : Nat → Nat}
    {P g L pb wb ob az nZ ctrl eW m nW tSize wE wM cb nR cbNext nRNext z : Nat}
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob)
    (hoz : ob + P * (L + 1) ≤ az) (hzc : az + nZ ≤ ctrl) (hcc : ctrl < cb)
    (hnext : cb + nR ≤ cbNext)
    (hfresh : ∀ t < nRNext, z.testBit (cbNext + t) = false) :
    mrPreN P L pb wb ob az nZ ctrl cbNext nRNext
      (setRegN (rmQN T P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z) cb nR 0) =
        setRegN (rmQN T P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z) cb nR 0 := by
  have hwidth : P * (L + 1) = P * L + P := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  have hcases : ((pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨
      (ob ≤ q ∧ q < ob + P * (L + 1)) ∨ (az ≤ q ∧ q < az + nZ) ∨
      q = ctrl) ∨ (cbNext ≤ q ∧ q < cbNext + nRNext) ∨
      ((q < pb + P * L ∨ pb + P * L + P ≤ q) ∧
        (q < wb + P * L ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + nZ ≤ q) ∧
        q ≠ ctrl ∧ (q < cbNext ∨ cbNext + nRNext ≤ q)) := by omega
  rcases hcases with h | h | h
  · rcases h with h | h | h | h | h <;>
      simp (disch := omega) only [mrPreN, rmQN, mrClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit]
  · have hz := hfresh (q - cbNext) (by omega)
    rw [show cbNext + (q - cbNext) = q by omega] at hz
    simp (disch := omega) only [mrPreN, rmQN, mrClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, hz]
  · exact mrPreN_testBit_out h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

#verify_clean rmQN_testBit_out
#verify_clean bandFrame_rmQN
#verify_clean rmQN_next_admission

/-- after pass `0`, its records forgotten -/
def rmX1 (T : Nat → Nat) (P g L pb wb ob tg sr az nZ ctrl cb M eW m nW tSize wE wM z : Nat) :
    Nat :=
  setRegN (mrQN T P g L pb wb ob tg sr az nZ ctrl eW m 0 nW tSize wE wM
    (mrPreN P L pb wb ob az nZ ctrl cb (2 * nW * M) z)) cb (cb + nW * M - cb) 0

/-- the layout: pass `0`'s target and source by the parity of `m` -/
structure RMLay (dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hP : 0 < P
  hpw : pb + P * (L + 1) ≤ wb
  hwo : wb + P * (L + 1) ≤ ob
  hoz : ob + P * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + 2 * nW * laM (wE + wM) W ≤ dim
  hpar : (m % 2 = 0 ∧ tg = wb ∧ sr = pb) ∨ (m % 2 = 1 ∧ tg = pb ∧ sr = wb)

variable {dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

theorem rm_adm0 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z) =
      mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb + P * L ∨ pb + P * L + P ≤ q) ∧ (q < wb + P * L ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hr with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
      Nat.zero_testBit, Nat.sub_self]

theorem rm_lt0 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z < 2 ^ dim := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  unfold mrPreN mrClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

theorem rm_lt1 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
      tSize wE wM z < 2 ^ dim := by
  have h0 := rm_lt0 G hz
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  unfold rmX1 mrQN mrClrN
  rcases hpar with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt h0
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

/-- the data registers and the exponent window survive the clears -/
theorem rm_pre_get (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) (z : Nat)
    {r n : Nat} (hr : (r = pb ∧ n = P * L) ∨ (r = wb ∧ n = P * L) ∨ (r = eb + ew * wE ∧ n = wE)) :
    getRegN (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z) r n =
      getRegN z r n := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact getRegN_congr (fun j hj ↦ by
    simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_out])

theorem rm_x1_get (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    getRegN (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM z) sr (P * L) = getRegN z sr (P * L) ∧
    getRegN (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM z) (eb + ew * wE) wE = getRegN z (eb + ew * wE) wE ∧
    getRegN (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM z) tg (P * L) =
      mrAccN T P g L m 0 nW tSize wE wM (getRegN z tg (P * L)) (getRegN z sr (P * L))
        (getRegN z (eb + ew * wE) wE) nW := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  have hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb) := by
    rcases hpar with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hsr := rm_pre_get G z (r := sr) (n := P * L) (by omega)
  have htg := rm_pre_get G z (r := tg) (n := P * L) (by omega)
  have heW := rm_pre_get G z (r := eb + ew * wE) (n := wE) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsr]
    exact getRegN_congr (fun j hj ↦ by
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) only [rmX1, mrQN, mrClrN, testBit_setRegN_out])
  · rw [← heW]
    exact getRegN_congr (fun j hj ↦ by
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) only [rmX1, mrQN, mrClrN, testBit_setRegN_out])
  · unfold rmX1 mrQN mrAt
    rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same,
      Nat.mod_eq_of_lt (mrAcc_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _), hsr, htg, heW]

theorem rm_adm1 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + nW * laM (wE + wM) W) (nW * laM (wE + wM) W)
      (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z) =
      rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      (pb ≤ q ∧ q < pb + P * L) ∨ (wb ≤ q ∧ q < wb + P * L) ∨
      ((q < pb ∨ pb + P * L + P ≤ q) ∧ (q < wb ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hpar with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases hr with h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [rmX1, mrQN, mrPreN, mrClrN, testBit_setRegN_in,
      testBit_setRegN_out, Nat.zero_testBit, Nat.sub_self]

theorem rm_fI1 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) :
    BandFrame (mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + nW * laM (wE + wM) W)
      (nW * laM (wE + wM) W)) cb (cb + nW * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  exact (((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem rm_fO1 (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) :
    BandFrame (fun x ↦ setRegN (mrQN T P g L pb wb ob sr tg az (lwS wE wM) ctrl (eb + ew * wE)
      m 1 nW tSize wE wM x) (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0) cb
      (cb + nW * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  have hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb) := by
    rcases hpar with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hsc : sr + P * L ≤ cb := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have htc : tg + P * L ≤ cb := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  unfold mrQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on ?_ sr (P * L) _ (Or.inl hsc) ?_)
    _ _ (fun _ ↦ 0) (Or.inr le_rfl) (fun _ _ _ ↦ rfl)
  · unfold mrClrN
    exact ((((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))
  · intro x y hxy
    beta_reduce
    unfold mrAt
    rw [getRegN_congr (fun j hj ↦ hxy (sr + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (tg + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (eb + ew * wE + j) (Or.inl (by omega)))]

/-- after both passes: the two registers hold `rwMulP` and `rwMulW` -/
theorem rm_final (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb) (z : Nat) :
    setRegN (mrQN T P g L pb wb ob sr tg az (lwS wE wM) ctrl (eb + ew * wE) m 1 nW tSize wE wM
      (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW
        tSize wE wM z)) (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0 =
      setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM z) cb
        (cb + 2 * nW * laM (wE + wM) W - cb) 0 := by
  obtain ⟨hs, he, ht⟩ := rm_x1_get (T := T) (tSize := tSize) G z
  have hsr := rm_pre_get G z (r := sr) (n := P * L) (by
    rcases G.hpar with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega)
  have htg := rm_pre_get G z (r := tg) (n := P * L) (by
    rcases G.hpar with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega)
  have heW := rm_pre_get G z (r := eb + ew * wE) (n := wE) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  unfold mrQN mrAt
  rw [hs, he, ht]
  unfold rmX1 mrQN mrAt
  rw [hsr, htg, heW]
  have ⟨hwE, hwM, hP, hpw, hwo, hoz, hze, hec, hcc, hcbd, hpar⟩ := G
  have e : P * (L + 1) = P * L + P := by ring
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  unfold rmQN rmPN rmWN
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (pb ≤ q ∧ q < pb + P * L) ∨ (wb ≤ q ∧ q < wb + P * L) ∨
      (pb + P * L ≤ q ∧ q < pb + P * L + P) ∨
      (wb + P * L ≤ q ∧ q < wb + P * L + P) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨
      q = ctrl ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      (cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + 2 * nW * laM (wE + wM) W) ∨
      ((q < pb ∨ pb + P * L + P ≤ q) ∧ (q < wb ∨ wb + P * L + P ≤ q) ∧
        (q < ob ∨ ob + P * (L + 1) ≤ q) ∧ (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb ∨ cb + 2 * nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hpar with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  · rw [if_pos hm, if_pos hm]
    rcases hr with h | h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
        Nat.zero_testBit, Nat.sub_self]
  · have hm' : ¬ m % 2 = 0 := by omega
    rw [if_neg hm', if_neg hm']
    rcases hr with h | h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
        Nat.zero_testBit, Nat.sub_self]

/-- the two passes in sequence -/
theorem rm_chain (G : RMLay dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb)
    (C0 C1 : BaseCom dim)
    (h0 : MargAction C0 (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W))
      (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (mrQN T P g L pb wb ob tg sr az (lwS wE wM) ctrl (eb + ew * wE) m 0 nW
        tSize wE wM z) cb (cb + nW * laM (wE + wM) W - cb) 0))
    (h1 : MargAction C1 (mrPreN P L pb wb ob az (lwS wE wM) ctrl (cb + nW * laM (wE + wM) W)
        (nW * laM (wE + wM) W))
      (restWires dim (gapWires dim (cb + nW * laM (wE + wM) W)
        (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (mrQN T P g L pb wb ob sr tg az (lwS wE wM) ctrl (eb + ew * wE) m 1 nW
        tSize wE wM z) (cb + nW * laM (wE + wM) W)
        (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
      (c_eval (Com.useq C0 C1)
        (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W))
          α * (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb
            (2 * nW * laM (wE + wM) W)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m
          nW tSize wE wM z) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE)
          m nW tSize wE wM z) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) α)ᴴ := by
  have hcbd := G.hcbd
  have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
  have hR0 : ∀ q ∈ restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)),
      cb ≤ q ∧ q < cb + nW * laM (wE + wM) W := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have hR1' : ∀ q ∈ restWires dim (gapWires dim (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W)),
      cb + nW * laM (wE + wM) W ≤ q ∧ q < cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W :=
    fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have hO1 := rm_fO1 (T := T) (tSize := tSize) G
  have s0 := h0.on_wordKet (gapRest_lt (by omega))
    (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)) α
    (fun z hz ↦ ⟨rm_lt0 G hz, rm_adm0 G z⟩) (fun z _ q hq ↦ by
      have := hR0 q hq
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
  have hρ0 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C0 _ (wordKet_posSemidef dim
    (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)) α)
  have s1 := h1.afterS (fun x ↦ mrPreN P L pb wb ob az (lwS wE wM) ctrl
      (cb + nW * laM (wE + wM) W) (nW * laM (wE + wM) W) x = x)
    (gapRest_lt (by omega)) (gapRest_lt (by omega))
    (fun q hq ↦ (rm_fI1 G).setFrame (hR0 q hq).1 (hR0 q hq).2) (fun _ _ hx ↦ hx)
    (fun x _ _ q hq ↦ hO1.1 x q (hR0 q hq).1 (hR0 q hq).2)
    (fun x _ _ ↦ hO1.clr _ hR0 x)
    (fun x hx hxi q hq ↦ by
      have := hR1' q hq
      show (setRegN _ (cb + nW * laM (wE + wM) W) _ 0).testBit q = false
      rw [testBit_setRegN_in this.1 (by omega), Nat.zero_testBit])
    _ hρ0 α (fun z ↦ rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W)
      (eb + ew * wE) m nW tSize wE wM z) (fun z hz ↦ ⟨rm_lt1 G hz, rm_adm1 G z⟩) s0
  have hfun : (fun z ↦ setRegN (mrQN T P g L pb wb ob sr tg az (lwS wE wM) ctrl (eb + ew * wE)
      m 1 nW tSize wE wM (rmX1 T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (laM (wE + wM) W)
        (eb + ew * wE) m nW tSize wE wM z)) (cb + nW * laM (wE + wM) W)
      (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W - (cb + nW * laM (wE + wM) W)) 0) =
      (fun z ↦ setRegN (rmQN T P g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE
        wM z) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) :=
    funext (fun z ↦ rm_final G z)
  rw [c_eval_useq, show restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)) =
      restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W)) by
    rw [e2, Nat.add_assoc],
    forgetRest_perm dim (gapRest_split2 (a := cb) (b := cb + nW * laM (wE + wM) W)
      (c := cb + nW * laM (wE + wM) W + nW * laM (wE + wM) W) (by omega) (by omega) (by omega)),
    s1, hfun]

end RMWords

end GERunway

#verify_clean GERunway.rm_final
#verify_clean GERunway.rm_chain
