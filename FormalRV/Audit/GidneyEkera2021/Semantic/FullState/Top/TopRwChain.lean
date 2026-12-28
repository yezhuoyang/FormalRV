import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwPrefix
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Chain

/-!
# The eight statements of `ge2021Ideal` with runways compose

This module composes the eight statements of the runway top program, each callee entering through
its row's action only (`rw_top_chain`, over the layout `RwTopGeom`). Statements 1-4 give the
prepared coset superposition (`rw_prefix`); the mod-exp row admits its words and writes the actual
register pair `physT` with its records forgotten (`rw_pre_fix`, `rw_out5`); the inverse QFT row
commutes with forgetting those records and moves the state again; the exponent measurement carries
the exponent band's distribution to the exponent records and clears the band, and the readout keeps
them (`rw_meas`).
-/

set_option autoImplicit false

/-! ## `ge2021Ideal` with runways: the eight statements compose

Statements 1-4 give the prepared coset superposition (`rw_prefix`). The mod-exp row admits its
words and writes the actual register pair `physT` (`rw_pre_fix`, `rw_out5`), its records
forgotten. The inverse QFT row commutes with forgetting those records and moves the state again;
the exponent measurement carries the exponent band's distribution to the exponent records and
clears the exponent band, and the readout keeps them (`rw_meas`). Every callee enters through its
row's action only. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.SharedGadgets.IQFT (iqftState)
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the runway top layout, in the source's order: two registers of `P·(L+1)` wires, the
lookup-output area, the zones, the exponent band and the control; the preparations borrow the
output area as their accumulator and any adder band below the control; the band has `n`
wires, of which the first `nE` are measured into records -/
structure RwTopGeom (dim bits cm P L pb wb ob add az nZ xw ctrl n nE MR : Nat) : Prop where
  hn : 0 < n
  pw : pb + P * (L + 1) ≤ wb
  wo : wb + P * (L + 1) ≤ ob
  oz : ob + P * (L + 1) ≤ az
  zx : az + nZ ≤ xw
  xc : xw + n ≤ ctrl
  oa : ob + bits + cm ≤ add
  ac : add + bits + cm + 1 ≤ ctrl
  fit : ctrl + 1 + MR + nE + P * (L + 1) ≤ dim

/-- the scratch cells the top row clears: the zones and the lookup-output area -/
def rwZc (az nZ ob OW : Nat) : List (Nat × Bool) :=
  zeroBandCells az nZ ++ zeroBandCells ob OW

/-- the actual runway state after the exponentiation, its records forgotten: the exponent is
the first `nE` wires of the band -/
noncomputable def rwV5 (dim : Nat) (T : Nat → Nat) (P G L cm N wE wM nW tSize pb wb xw nM ctrl nE :
    Nat) :
    Vec dim :=
  ∑ x ∈ ixSet (P * cm) nE, topB4 (P * cm) nE •
    word dim (rtwN pb wb xw nE ctrl (P * L) (physT T P G L cm N wE wM nW tSize nM x))

/-- the state after the inverse QFT on the `nE` exponent wires, its records forgotten -/
noncomputable def rwV6 (dim : Nat) (T : Nat → Nat)
    (P G L cm N wE wM nW tSize pb wb xw nM ctrl nA nE : Nat) : Vec dim :=
  ∑ x ∈ ixSet (P * cm) nE, topB4 (P * cm) nE •
    BandSup dim xw nE (iqftK 1 nA nE)
      (rtwN pb wb xw nE ctrl (P * L) (physT T P G L cm N wE wM nW tSize nM x))

/-! ### The mod-exp row on the prepared words -/

theorem rw_pre_fix {P G L cm N pb wb ob az nZ xw n ctrl MR : Nat} (hL : L = G + cm)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hze : az + nZ ≤ xw) (hxc : xw + n ≤ ctrl) (x : (Nat × Nat) × Nat) :
    mrPreN P L pb wb ob az nZ ctrl (ctrl + 1) MR (rwU4 G cm P N pb wb xw n ctrl x) =
      rwU4 G cm P N pb wb xw n ctrl x := by
  subst hL
  apply Nat.eq_of_testBit_eq
  intro q
  have hPL : P * (G + cm + 1) = P * (G + cm) + P := by ring
  simp only [mrPreN, mrClrN, rwU4, testBit_setRegN, rtw_bit, Nat.zero_testBit]
  split_ifs <;> first | rfl | omega | (simp; omega) | simp_all

theorem rw_getReg {pb wb xw n ctrl PL : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw)
    (hxc : xw + n ≤ ctrl) (t : Nat × Nat × Nat) (h1 : t.2.1 < 2 ^ PL) (h2 : t.2.2 < 2 ^ PL)
    (he : t.1 < 2 ^ n) :
    getRegN (rtwN pb wb xw n ctrl PL t) pb PL = t.2.1 ∧
      getRegN (rtwN pb wb xw n ctrl PL t) wb PL = t.2.2 ∧
      getRegN (rtwN pb wb xw n ctrl PL t) xw n = t.1 := by
  obtain ⟨g1, g2, g3⟩ := rtw_get hpw hwx hxc t
  rw [Nat.mod_eq_of_lt h1] at g1
  rw [Nat.mod_eq_of_lt h2] at g2
  rw [Nat.mod_eq_of_lt he] at g3
  exact ⟨g1, g2, g3⟩

/-- the exponent band read at its full `B` wires returns a word written on its first `n` -/
theorem rtw_get_wide {pb wb xw n B ctrl PL : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw)
    (hxc : xw + B ≤ ctrl) (hn : n ≤ B) (t : Nat × Nat × Nat) (he : t.1 < 2 ^ n) :
    getRegN (rtwN pb wb xw n ctrl PL t) xw B = t.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, rtw_bit]
  by_cases hi : i < n
  · rw [decide_eq_true (by omega), Bool.true_and, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  · have ht : t.1.testBit i = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [ht]
    by_cases hB : i < B
    · rw [decide_eq_true hB, Bool.true_and, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [decide_eq_false hB, Bool.false_and]

/-- the mod-exp row's output on a prepared word is the actual register pair; the exponent is
written on the band's first `n` wires and read by the windows over the whole band -/
theorem rw_out5 (T : Nat → Nat) {P G L cm N pb wb ob az nZ xw nM wE wM nW tSize ctrl MR n : Nat}
    (hL : L = G + cm) (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob)
    (hoz : ob + P * (L + 1) ≤ az) (hze : az + nZ ≤ xw) (hxc : xw + nM * wE ≤ ctrl)
    (hn : n ≤ nM * wE) (x : (Nat × Nat) × Nat) (he : x.2 < 2 ^ n) :
    setRegN (reQN T P G L pb wb ob az nZ ctrl xw nM wE wM nW tSize
        (rwU4 G cm P N pb wb xw n ctrl x)) (ctrl + 1) (ctrl + 1 + MR - (ctrl + 1)) 0 =
      rtwN pb wb xw n ctrl (P * L) (physT T P G L cm N wE wM nW tSize nM x) := by
  subst hL
  have hPL : P * (G + cm + 1) = P * (G + cm) + P := by ring
  obtain ⟨g1, g2, -⟩ := rw_getReg (pb := pb) (wb := wb) (xw := xw) (n := n)
    (ctrl := ctrl) (PL := P * (G + cm)) (by omega) (by omega) (by omega)
    (x.2, cosetEnc G cm P N 1 x.1.1, cosetEnc G cm P N 0 x.1.2) (cosetEnc_lt _ _ _ _ _ _)
    (cosetEnc_lt _ _ _ _ _ _) he
  have g3 := rtw_get_wide (pb := pb) (wb := wb) (xw := xw) (n := n) (B := nM * wE)
    (ctrl := ctrl) (PL := P * (G + cm)) (by omega) (by omega) hxc hn
    (x.2, cosetEnc G cm P N 1 x.1.1, cosetEnc G cm P N 0 x.1.2) he
  have hS : reSN T P G (G + cm) pb wb xw nM wE wM nW tSize nM
      (rwU4 G cm P N pb wb xw n ctrl x) =
      rsStateN T P G (G + cm) wE wM (cosetEnc G cm P N 1 x.1.1) (cosetEnc G cm P N 0 x.1.2) x.2
        nW tSize nM := by
    unfold reSN rwU4
    rw [g1, g2, g3]
  unfold reQN physT
  rw [hS]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [mrClrN, rwU4, testBit_setRegN, rtw_bit, Nat.zero_testBit]
  split_ifs <;> first | rfl | omega | (simp; omega) | simp_all

/-! ### Statements 7-8 -/

/-- the exponent measurement and the readout on the retained state: the exponent records read
the exponent band's distribution before them, the exponent band and the scratch cells end clear,
and the trace is kept -/
theorem rw_meas {dim n xw cb7 cb8 RW ab : Nat} (Zc : List (Nat × Bool))
    (hxc : xw + n ≤ cb7) (hcc : cb7 + n ≤ cb8) (hfit : cb8 + RW ≤ dim)
    (hZ : ∀ p ∈ Zc, p.1 < dim ∧ (p.1 < xw ∨ xw + n ≤ p.1) ∧ p.1 < cb8 ∧
      (p.1 < cb7 ∨ cb7 + n ≤ p.1))
    (C7 C8 : BaseCom dim) (hOK7 : ComOK C7) (hOK8 : ComOK C8)
    (a7 : ∀ z, z < 2 ^ dim →
      c_eval C7 (word dim (erPN cb7 n z) * (word dim (erPN cb7 n z))ᴴ) =
        word dim (erQN xw cb7 n z) * (word dim (erQN xw cb7 n z))ᴴ)
    (a8 : ∀ z, z < 2 ^ dim →
      c_eval C8 (word dim (roPN cb8 RW z) * (word dim (roPN cb8 RW z))ᴴ) =
      word dim (roQN ab cb8 RW z) * (word dim (roQN ab cb8 RW z))ᴴ)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hL : satCells dim (zeroBandCells cb7 n ++ zeroBandCells cb8 RW ++ Zc) ρ) :
    (∀ w, w < 2 ^ n → bandReadsProb dim (strideWires cb7 1 n) w (c_eval C8 (c_eval C7 ρ)) =
      bandReadsProb dim (strideWires xw 1 n) w ρ) ∧
    satCells dim (zeroBandCells xw n ++ Zc) (c_eval C8 (c_eval C7 ρ)) ∧
    Matrix.trace (c_eval C8 (c_eval C7 ρ)) = Matrix.trace ρ ∧
    (c_eval C8 (c_eval C7 ρ)).PosSemidef := by
  have hZlt : ∀ p ∈ Zc, p.1 < dim := fun p hp ↦ (hZ p hp).1
  set L7 := zeroBandCells cb7 n with hL7
  set L8 := zeroBandCells cb8 RW with hL8
  have lt7 : ∀ p ∈ L7, p.1 < dim := zeroBand_lt (by omega)
  have lt8 : ∀ p ∈ L8, p.1 < dim := zeroBand_lt hfit
  have ltE : ∀ p ∈ zeroBandCells xw n, p.1 < dim := zeroBand_lt (by omega)
  have h7 : ∀ x, x < 2 ^ dim → Cells L7 x →
      c_eval C7 (word dim x * (word dim x)ᴴ) = word dim (erQN xw cb7 n x) *
        (word dim (erQN xw cb7 n x))ᴴ := by
    intro x hx hc
    have hp : erPN cb7 n x = x := setRegN_zero_self (fun S hS ↦ (cells_zeroBand.mp hc) S hS)
    rw [← a7 x hx, hp]
  have q7 : ∀ x q, (erQN xw cb7 n x).testBit q = if cb7 ≤ q ∧ q < cb7 + n then
      x.testBit (xw + (q - cb7)) else if xw ≤ q ∧ q < xw + n then false else x.testBit q :=
    fun x q ↦ erQN_bit
  have h8 : ∀ x, x < 2 ^ dim → Cells L8 x →
      c_eval C8 (word dim x * (word dim x)ᴴ) = word dim (roQN ab cb8 RW x) *
        (word dim (roQN ab cb8 RW x))ᴴ := by
    intro x hx hc
    have hp : roPN cb8 RW x = x := setRegN_zero_self (fun S hS ↦ (cells_zeroBand.mp hc) S hS)
    rw [← a8 x hx, hp]
  have q8 : ∀ x q, (q < cb8 ∨ cb8 + RW ≤ q) → (roQN ab cb8 RW x).testBit q = x.testBit q :=
    fun x q hq ↦ by unfold roQN; exact testBit_setRegN_out hq
  have hρL7 : satCells dim L7 ρ := satCells_of_sub dim _ _
    (fit_app (fit_app lt7 lt8) hZlt) (fun p hp ↦ List.mem_append_left _
      (List.mem_append_left _ hp)) ρ hL
  have hρ7 := c_eval_psd_preserving C7 ρ hρ
  have S7 : satCells dim (L8 ++ zeroBandCells xw n ++ Zc) (c_eval C7 ρ) := by
    apply cells_of_wordAction (L7 ++ L8 ++ Zc) _ (fit_app (fit_app lt7 lt8) hZlt)
      (fit_app (fit_app lt8 ltE) hZlt) C7 (erQN xw cb7 n) _ _ ρ hρ hL
    · intro x hx hc
      exact h7 x hx (cells_append.mp (cells_append.mp hc).1).1
    · intro x hx hc
      obtain ⟨h78, hz⟩ := cells_append.mp hc
      obtain ⟨_, h8c⟩ := cells_append.mp h78
      refine cells_append.mpr ⟨cells_append.mpr ⟨?_, ?_⟩, ?_⟩
      · refine cells_zeroBand.mpr (fun i hi ↦ ?_)
        rw [q7, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (cells_zeroBand.mp h8c) i hi
      · refine cells_zeroBand.mpr (fun i hi ↦ ?_)
        rw [q7, ite_eq_right (by omega), ite_eq_left (by omega)]
      · intro p hp
        have := hZ p hp
        rw [q7, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hz p hp
  refine ⟨fun w hw ↦ ?_, ?_, ?_, c_eval_psd_preserving C8 _ hρ7⟩
  · rw [marginal_of_wordAction (B := cb7) (by omega) (by omega) L8 lt8 C8 hOK8
        (roQN ab cb8 RW) h8 (fun x _ _ i hi ↦ q8 x _ (by omega)) _
        (satCells_of_sub dim _ _ (fit_app (fit_app lt8 ltE) hZlt)
          (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) _ S7) w hw,
      marginal_of_wordAction (B := xw) (by omega) (by omega) L7 lt7 C7 hOK7
        (erQN xw cb7 n) h7 (fun x _ _ i hi ↦ by
          rw [q7, ite_eq_left (by omega)]; congr 1; omega) ρ hρL7 w hw]
  · apply cells_of_wordAction (L8 ++ zeroBandCells xw n ++ Zc) _
      (fit_app (fit_app lt8 ltE) hZlt) (fit_app ltE hZlt) C8 (roQN ab cb8 RW) _ _
      (c_eval C7 ρ) hρ7 S7
    · intro x hx hc
      exact h8 x hx (cells_append.mp (cells_append.mp hc).1).1
    · intro x hx hc
      obtain ⟨h8e, hz⟩ := cells_append.mp hc
      obtain ⟨_, he⟩ := cells_append.mp h8e
      refine cells_append.mpr ⟨cells_zeroBand.mpr (fun i hi ↦ ?_), fun p hp ↦ ?_⟩
      · rw [q8 x _ (by omega)]; exact (cells_zeroBand.mp he) i hi
      · have := hZ p hp
        rw [q8 x _ (by omega)]; exact hz p hp
  · rw [c_eval_trace_preserving hOK8, c_eval_trace_preserving hOK7]

/-! ### The chain -/

/-- the eight statements with runways, each through its row. The exponent is the first `nE`
wires of the `nM·wE` band; the band's other wires stay clear throughout. -/
theorem rw_top_chain {dim bits cm N G L P pb wb ob add az nZ xw ctrl wE wM nM nW tSize nA nE MR
    ab RW : Nat} (T : Nat → Nat)
    (Gm : RwTopGeom dim bits cm P L pb wb ob add az nZ xw ctrl (nM * wE) nE MR)
    (hP : P = (bits + G - 1) / G) (hL : L = G + cm) (hfitPL : bits + cm ≤ P * L)
    (hRW : RW = P * (L + 1)) (hnE : nE ≤ nM * wE) (hnA : nA ≤ nE)
    (C1 C2 C3 C4 C5 C6 C7 C8 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prZ0N bits cm G pb ob add z) (prOut dim bits cm G N 1 pb ob add))
    (p2 : PairAction C2 (fun z ↦ prZ0N bits cm G wb ob add z) (prOut dim bits cm G N 0 wb ob add))
    (p3 : PairAction C3 (fun z ↦ setRegN z xw nE 0)
      (fun z ↦ hadS nE • ∑ x ∈ Finset.range (2 ^ nE), word dim (setRegN z xw nE x)))
    (e4 : Nat → Nat) (p4 : PairAction C4 id (fun z ↦ word dim (e4 z)))
    (he4 : ∀ z, z.testBit ctrl = false → e4 z = setRegN z ctrl 1 1)
    (m5 : MargAction C5 (mrPreN P L pb wb ob az nZ ctrl (ctrl + 1) MR)
      (restWires dim (gapWires dim (ctrl + 1) (ctrl + 1 + MR)))
      (fun z ↦ setRegN (reQN T P G L pb wb ob az nZ ctrl xw nM wE wM nW tSize z) (ctrl + 1)
        (ctrl + 1 + MR - (ctrl + 1)) 0))
    (i6 : PairAction C6 id (iqftState dim xw 1 nA nE))
    (ok7 : ComOK C7)
    (a7 : ∀ z, z < 2 ^ dim →
      c_eval C7 (word dim (erPN (ctrl + 1 + MR) nE z) *
        (word dim (erPN (ctrl + 1 + MR) nE z))ᴴ) =
      word dim (erQN xw (ctrl + 1 + MR) nE z) *
        (word dim (erQN xw (ctrl + 1 + MR) nE z))ᴴ)
    (ok8 : ComOK C8)
    (a8 : ∀ z, z < 2 ^ dim →
      c_eval C8 (word dim (roPN (ctrl + 1 + MR + nE) RW z) *
        (word dim (roPN (ctrl + 1 + MR + nE) RW z))ᴴ) =
      word dim (roQN ab (ctrl + 1 + MR + nE) RW z) *
        (word dim (roQN ab (ctrl + 1 + MR + nE) RW z))ᴴ) :
    let ρ8 := c_eval C8 (c_eval C7 (c_eval C6 (c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2
      (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))))))
    let v6 := rwV6 dim T P G L cm N wE wM nW tSize pb wb xw nM ctrl nA nE
    (∀ w, w < 2 ^ nE →
      bandReadsProb dim (strideWires (ctrl + 1 + MR) 1 nE) w ρ8 =
        bandReadsProb dim (strideWires xw 1 nE) w (v6 * v6ᴴ)) ∧
    satCells dim (zeroBandCells xw nE ++ (zeroBandCells (xw + nE) (nM * wE - nE) ++
      rwZc az nZ ob (P * (L + 1)))) ρ8 ∧
    Matrix.trace ρ8 = Matrix.trace (v6 * v6ᴴ) ∧ ρ8.PosSemidef := by
  intro ρ8 v6
  have ⟨hn, hpw, hwo, hoz, hzx, hxc, hoa, hac, hfit⟩ := Gm
  subst hL
  set n := nM * wE with hnd
  set R5 := restWires dim (gapWires dim (ctrl + 1) (ctrl + 1 + MR)) with hR5d
  have hR5 : ∀ w ∈ R5, ctrl + 1 ≤ w ∧ w < ctrl + 1 + MR := fun w hw ↦
    (mem_gapRest (by omega) w).mp hw
  have hR5lt : ∀ w ∈ R5, w < dim := gapRest_lt (by omega)
  have hPL : P * (G + cm + 1) = P * (G + cm) + P := by ring
  -- statements 1-4
  have s4 := rw_prefix (N := N) (acc := ob) (add := add) (xw := xw) (n := nE) (ctrl := ctrl)
    (dim := dim) (pb := pb) (wb := wb) (by rw [← hP]; omega) (by rw [← hP]; omega) hoa
    (by rw [← hP]; omega) (by omega) (by omega) (by rw [← hP]; exact hfitPL) C1 C2 C3 C4 p1 p2
    p3 e4 p4 he4
  rw [← hP] at s4
  -- the prepared words
  set u4 : (Nat × Nat) × Nat → Nat := fun x ↦ rwU4 G cm P N pb wb xw nE ctrl x with hu4d
  have lt4 : ∀ x, u4 x < 2 ^ dim := fun x ↦ rtw_lt (by omega) (by omega) (by omega) (by omega) _
  have hmem : ∀ x ∈ ixSet (P * cm) nE, x.2 < 2 ^ nE := by
    intro x hx
    simp only [ixSet, Finset.mem_product, Finset.mem_range] at hx
    exact hx.2
  -- statement 5
  have hmp : ∀ x ∈ ixSet (P * cm) nE, u4 x < 2 ^ dim ∧
      mrPreN P (G + cm) pb wb ob az nZ ctrl (ctrl + 1) MR (u4 x) = u4 x :=
    fun x _ ↦ ⟨lt4 x, rw_pre_fix rfl hpw hwo hoz hzx (by omega) x⟩
  have hout0 : ∀ z, ∀ w ∈ R5, (setRegN (reQN T P G (G + cm) pb wb ob az nZ ctrl xw nM wE wM nW
      tSize z) (ctrl + 1) (ctrl + 1 + MR - (ctrl + 1)) 0).testBit w = false := by
    intro z w hw
    have := hR5 w hw
    rw [testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit]
  have s5 := m5.on_sum hR5lt (ixSet (P * cm) nE) (fun _ ↦ topB4 (P * cm) nE) u4 hmp
    (fun x _ w hw ↦ hout0 _ w hw)
  beta_reduce at s5
  have hsum5 : ∀ (f : Nat → Vec dim), ∑ x ∈ ixSet (P * cm) nE, topB4 (P * cm) nE •
      f (setRegN (reQN T P G (G + cm) pb wb ob az nZ ctrl xw nM wE wM nW tSize (u4 x))
        (ctrl + 1) (ctrl + 1 + MR - (ctrl + 1)) 0) =
      ∑ x ∈ ixSet (P * cm) nE, topB4 (P * cm) nE •
        f (rtwN pb wb xw nE ctrl (P * (G + cm))
          (physT T P G (G + cm) cm N wE wM nW tSize nM x)) :=
    fun f ↦ Finset.sum_congr rfl (fun x hx ↦ by
      rw [rw_out5 T rfl hpw hwo hoz hzx hxc hnE x (hmem x hx)])
  rw [hsum5 (word dim)] at s5
  set ρ5 := c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2 (c_eval C1
    (word dim 0 * (word dim 0)ᴴ))))) with hρ5d
  have hρ5 : ρ5.PosSemidef := c_eval_psd_preserving _ _
    (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _
      (c_eval_psd_preserving _ _ (Matrix.posSemidef_self_mul_conjTranspose _)))))
  set act := rwV5 dim T P G (G + cm) cm N wE wM nW tSize pb wb xw nM ctrl nE with hactd
  have f5 : forgetRest dim R5 ρ5 = act * actᴴ := by
    rw [hρ5d, s4]
    exact s5
  -- statement 6
  have i6' : PairAction C6 id (BandSup dim xw nE (iqftK 1 nA nE)) := by
    have h := iqftState_bandSup dim xw 1 nA nE (by omega)
    rw [Nat.mul_one] at h
    rw [← h]; exact i6
  have c6 := forget_comm_bandSup (iqftK 1 nA nE) i6' R5 hR5lt
    (fun w hw ↦ Or.inr (by have := hR5 w hw; omega)) ρ5
  set w5 : (Nat × Nat) × Nat → Nat := fun x ↦
    rtwN pb wb xw nE ctrl (P * (G + cm)) (physT T P G (G + cm) cm N wE wM nW tSize nM x)
    with hw5d
  have lt5 : ∀ x, w5 x < 2 ^ dim := fun x ↦ rtw_lt (by omega) (by omega) (by omega) (by omega) _
  have s6 := i6'.on_sum (ixSet (P * cm) nE) (fun _ ↦ topB4 (P * cm) nE) w5
    (fun x _ ↦ ⟨lt5 x, rfl⟩)
  beta_reduce at s6
  set ρ6 := c_eval C6 ρ5 with hρ6d
  have hρ6 : ρ6.PosSemidef := c_eval_psd_preserving _ _ hρ5
  have f6 : forgetRest dim R5 ρ6 = v6 * v6ᴴ := by
    rw [hρ6d, c6, f5]
    exact s6
  -- the words of `v6` meet the measuring rows' admission; the scratch and the band's idle
  -- wires are clear
  set Zc := zeroBandCells (xw + nE) (n - nE) ++ rwZc az nZ ob (P * (G + cm + 1)) with hZcd
  set L6 := zeroBandCells (ctrl + 1 + MR) nE ++ zeroBandCells (ctrl + 1 + MR + nE) RW ++ Zc
    with hL6d
  have hL6lt : ∀ p ∈ L6, p.1 < dim := by
    intro p hp
    simp only [hL6d, hZcd, rwZc, List.mem_append] at hp
    rcases hp with (hp | hp) | (hp | hp | hp) <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6pos : ∀ p ∈ L6, (ctrl + 1 + MR ≤ p.1 ∧ p.1 < ctrl + 1 + MR + nE + RW) ∨
      (xw + nE ≤ p.1 ∧ p.1 < xw + n) ∨ (az ≤ p.1 ∧ p.1 < az + nZ) ∨
      (ob ≤ p.1 ∧ p.1 < ob + P * (G + cm + 1)) := by
    intro p hp
    simp only [hL6d, hZcd, rwZc, List.mem_append] at hp
    rcases hp with (hp | hp) | (hp | hp | hp) <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6false : ∀ p ∈ L6, p.2 = false := by
    intro p hp
    simp only [hL6d, hZcd, rwZc, List.mem_append] at hp
    rcases hp with (hp | hp) | (hp | hp | hp) <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> rfl
  have hcell : ∀ x v', Cells L6 (setRegN (w5 x) xw nE v') := by
    intro x v' p hp
    rw [hL6false p hp]
    have hq := hL6pos p hp
    rw [testBit_setRegN, ite_eq_right (by omega), hw5d]
    dsimp only
    rw [rtw_bit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have hfix6 : cellsProj dim L6 * v6 = v6 := by
    simp only [v6, rwV6, BandSup, Matrix.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    congr 1
    refine Finset.sum_congr rfl (fun v' _ ↦ ?_)
    congr 1
    exact cellsProj_word_of_cells hL6lt (hcell x v')
  have hdis : ∀ p ∈ L6, ∀ w ∈ R5, p.1 ≠ w := by
    intro p hp w hw
    have := hL6pos p hp
    have := hR5 w hw
    omega
  have hL6ρ : satCells dim L6 ρ6 := satCells_of_forgetRest L6 R5 hL6lt hR5lt hdis ρ6 hρ6
    (by rw [f6]; exact satCells_of_fix hfix6)
  -- statements 7-8
  have hm := rw_meas Zc (xw := xw) (n := nE) (cb7 := ctrl + 1 + MR)
    (cb8 := ctrl + 1 + MR + nE) (RW := RW) (ab := ab) (by omega) (by omega) (by omega)
    (fun p hp ↦ by
      have h1 : (xw + nE ≤ p.1 ∧ p.1 < xw + n) ∨ (az ≤ p.1 ∧ p.1 < az + nZ) ∨
          (ob ≤ p.1 ∧ p.1 < ob + P * (G + cm + 1)) := by
        simp only [hZcd, rwZc, List.mem_append] at hp
        rcases hp with hp | hp | hp <;>
          obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
      refine ⟨by omega, by omega, by omega, by omega⟩)
    C7 C8 ok7 ok8 a7 a8 ρ6 hρ6 hL6ρ
  obtain ⟨hev, hcl, htr, hpsd⟩ := hm
  have hdisE : ∀ w ∈ R5, ∀ q ∈ strideWires xw 1 nE, q ≠ w := by
    intro w hw q hq
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_one _ _ _).mp hq
    have := hR5 w hw
    omega
  refine ⟨fun w hw ↦ ?_, hcl, ?_, hpsd⟩
  · rw [hev w hw, ← bandReadsProb_forgetRest_eq _ R5 hR5lt hdisE w ρ6, f6]
  · rw [htr, ← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim R5 hR5lt ρ6, f6]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_out5
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_meas
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_chain
