import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Bridge
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ExpMeasureRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTFold
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ReadoutRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.IqftBand
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Measure
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Prefix

/-!
# The eight statements of `ge2021Ideal` compose

This module composes the eight statements of the top program `ge2021Ideal`, each callee entering
through its row's action only (`top_chain`, over the layout `TopGeom`). Statements 1-4 give the
prepared superposition (`top_prefix`); the mod-exp row moves it with its records forgotten
(`MargAction.on_sum`); the inverse QFT row commutes with forgetting those records
(`forget_comm_bandSup`) and moves it again; and the two measuring rows carry the exponent band's
distribution to the exponent records and clear the exponent band (`top_meas`). The mod-exp row is
read through any row that fixes the prepared words and writes `topOut5` of them.
-/

set_option autoImplicit false

/-! ## `ge2021Ideal`: the eight statements compose

Statements 1-4 give the prepared superposition (`top_prefix`). The mod-exp row moves it, its
records forgotten (`MargAction.on_sum`). The inverse QFT row commutes with forgetting those records
(`forget_comm_bandSup`) and moves it again. The two measuring rows carry the exponent band's
distribution to the exponent records and clear the exponent band (`top_meas`). Every callee
enters through its row's action only. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Audit.Shared FormalRV.Audit.Shared.FullState
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.SharedGadgets.IQFT (iqftState)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the top-level layout, in the source's order -/
structure TopGeom (dim bits cm N pb wb acc add az nZ xw rb ctrl n MR : Nat) : Prop where
  hb : 0 < bits
  hN : 1 < N
  cap : N * 2 ^ cm ≤ 2 ^ bits
  hn : 0 < n
  pw : pb + (2 * bits + 1) ≤ wb
  wz : wb + (2 * bits + 1) ≤ az
  za : az + nZ ≤ acc
  ad : acc + bits ≤ add
  ax : add + bits + 1 ≤ xw
  xr : xw + n ≤ rb
  rc : rb + n ≤ ctrl
  fit : ctrl + 1 + MR + n + (2 * bits + 1) ≤ dim

/-- the scratch cells the top row clears: zones, accumulator, adder -/
def topZc (bits az nZ acc add : Nat) : List (Nat × Bool) :=
  zeroBandCells az nZ ++ zeroBandCells acc bits ++ zeroBandCells add (bits + 1)

/-- the mod-exp row's output word -/
def topOut5 (T : Nat → Nat) (bits pb wb az nZ ctrl xw nM wE wM nW tSize MR z : Nat) : Nat :=
  setRegN (meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize z) (ctrl + 1)
    (ctrl + 1 + MR - (ctrl + 1)) 0

/-- the state after the inverse QFT, its mod-exp records forgotten -/
noncomputable def topV6 (dim : Nat) (T : Nat → Nat)
    (bits cm N pb wb az nZ ctrl xw nM wE wM nW tSize MR nA : Nat) : Vec dim :=
  ∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm (nM * wE),
    topB4 cm (nM * wE) • BandSup dim xw (nM * wE) (iqftK wE nA nM)
      (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR
        (topU4 bits N pb wb xw (nM * wE) ctrl x.2 x.1.1 x.1.2))

theorem cellsProj_word_of_cells {dim : Nat} {L : List (Nat × Bool)} (hL : ∀ p ∈ L, p.1 < dim)
    {x : Nat} (h : Cells L x) : cellsProj dim L * word dim x = word dim x := by
  show cellsProj dim L * f_to_vec dim _ = _
  rw [cellsProj_mul_f_to_vec dim L hL, (cellsInd_eq_one_iff _ _).mpr h, one_smul]
  rfl

theorem satCells_of_fix {dim : Nat} {L : List (Nat × Bool)} {ψ : Vec dim}
    (h : cellsProj dim L * ψ = ψ) : satCells dim L (ψ * ψᴴ) := by
  show cellsProj dim L * (ψ * ψᴴ) * (cellsProj dim L)ᴴ = _
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h]

theorem topOut5_lt (T : Nat → Nat) {dim bits pb wb az nZ ctrl xw nM wE wM nW tSize MR z : Nat}
    (hpw : pb + (2 * bits + 1) ≤ wb) (hwz : wb + (2 * bits + 1) ≤ az) (hzd : az + nZ ≤ ctrl)
    (hfit : ctrl + 1 + MR ≤ dim) (hz : z < 2 ^ dim) :
    topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR z < 2 ^ dim := by
  unfold topOut5 meQN maClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt
    hz (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

/-- the mod-exp row's admission fixes the prepared words -/
theorem top_pre_fix {dim bits cm N pb wb acc add az nZ xw rb ctrl n MR : Nat}
    (G : TopGeom dim bits cm N pb wb acc add az nZ xw rb ctrl n MR) (e j j' : Nat) :
    maPreN bits pb wb az nZ ctrl (ctrl + 1) MR (topU4 bits N pb wb xw n ctrl e j j') =
      topU4 bits N pb wb xw n ctrl e j j' := by
  have ⟨hb, hN, hcap, hn, hpw, hwz, hza, had, hax, hxr, hrc, hfit⟩ := G
  have hU := fun q ↦ topU4_bit bits N pb wb xw n ctrl e j j' q
  unfold maPreN maClrN
  rw [setRegN_zero_self (fun S hS ↦ by
      rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega),
        testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega), hU,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]),
    setRegN_self (fun S hS ↦ by
      rw [show S = 0 by omega, Nat.add_zero, testBit_setRegN, ite_eq_right (by omega),
        testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega), hU,
        ite_eq_left (by omega)]; rfl),
    setRegN_zero_self (fun S hS ↦ by
      rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega), hU,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]),
    setRegN_zero_self (fun S hS ↦ by
      rw [testBit_setRegN, ite_eq_right (by omega), hU, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]),
    setRegN_zero_self (fun S hS ↦ by
      rw [hU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)])]

#verify_clean top_pre_fix

/-- the eight statements, each through its row. The mod-exp row is read through any row
that fixes the prepared words and writes `topOut5` of them (`hfix5`, `hout5`). -/
theorem top_chain {dim bits cm N pb wb acc add az nZ xw rb ctrl wE wM nM nW tSize nA MR ab RW : Nat}
    (T : Nat → Nat) (G : TopGeom dim bits cm N pb wb acc add az nZ xw rb ctrl (nM * wE) MR)
    (hRW : RW = 2 * bits + 1) (hab : ab + RW ≤ ctrl + 1) (hnA : nA ≤ nM * wE)
    (C1 C2 C3 C4 C5 C6 C7 C8 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prepZeroN bits pb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits pb acc add z) pb bits (1 + j * N))))
    (p2 : PairAction C2 (fun z ↦ prepZeroN bits wb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits wb acc add z) wb bits (0 + j * N))))
    (p3 : PairAction C3 (fun z ↦ setRegN z xw (nM * wE) 0)
      (fun z ↦ hadS (nM * wE) • ∑ x ∈ Finset.range (2 ^ (nM * wE)),
        word dim (setRegN z xw (nM * wE) x)))
    (e4 : Nat → Nat) (p4 : PairAction C4 id (fun z ↦ word dim (e4 z)))
    (he4 : ∀ z, z.testBit ctrl = false → e4 z = setRegN z ctrl 1 1)
    (inp5 out5 : Nat → Nat)
    (m5 : MargAction C5 inp5 (restWires dim (gapWires dim (ctrl + 1) (ctrl + 1 + MR))) out5)
    (hfix5 : ∀ e j j', inp5 (topU4 bits N pb wb xw (nM * wE) ctrl e j j') =
      topU4 bits N pb wb xw (nM * wE) ctrl e j j')
    (hout5 : ∀ e j j', out5 (topU4 bits N pb wb xw (nM * wE) ctrl e j j') =
      topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR
        (topU4 bits N pb wb xw (nM * wE) ctrl e j j'))
    (i6 : PairAction C6 id (iqftState dim xw wE nA nM))
    (ok7 : ComOK C7)
    (a7 : ∀ z, z < 2 ^ dim →
      c_eval C7 (word dim (emPN rb (ctrl + 1 + MR) (nM * wE) z) *
        (word dim (emPN rb (ctrl + 1 + MR) (nM * wE) z))ᴴ) =
      word dim (emQN xw rb (ctrl + 1 + MR) (nM * wE) z) *
        (word dim (emQN xw rb (ctrl + 1 + MR) (nM * wE) z))ᴴ)
    (ok8 : ComOK C8)
    (a8 : ∀ z, z < 2 ^ dim →
      c_eval C8 (word dim (roPN (ctrl + 1 + MR + nM * wE) RW z) *
        (word dim (roPN (ctrl + 1 + MR + nM * wE) RW z))ᴴ) =
      word dim (roQN ab (ctrl + 1 + MR + nM * wE) RW z) *
        (word dim (roQN ab (ctrl + 1 + MR + nM * wE) RW z))ᴴ) :
    let ρ8 := c_eval C8 (c_eval C7 (c_eval C6 (c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2
      (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))))))
    let v6 := topV6 dim T bits cm N pb wb az nZ ctrl xw nM wE wM nW tSize MR nA
    (∀ w, w < 2 ^ (nM * wE) →
      bandReadsProb dim (strideWires (ctrl + 1 + MR) 1 (nM * wE)) w ρ8 =
        bandReadsProb dim (strideWires xw 1 (nM * wE)) w (v6 * v6ᴴ)) ∧
    satCells dim (zeroBandCells xw (nM * wE) ++ topZc bits az nZ acc add) ρ8 ∧
    Matrix.trace ρ8 = Matrix.trace (v6 * v6ᴴ) ∧ ρ8.PosSemidef := by
  intro ρ8 v6
  have ⟨hb, hN, hcap, hn, hpw, hwz, hza, had, hax, hxr, hrc, hfit⟩ := G
  set n := nM * wE with hnd
  set R5 := restWires dim (gapWires dim (ctrl + 1) (ctrl + 1 + MR)) with hR5d
  have hR5 : ∀ w ∈ R5, ctrl + 1 ≤ w ∧ w < ctrl + 1 + MR := fun w hw ↦
    (mem_gapRest (by omega) w).mp hw
  have hR5lt : ∀ w ∈ R5, w < dim := gapRest_lt (by omega)
  -- statements 1-4
  have hjN : ∀ j, j < 2 ^ cm → 1 + j * N < 2 ^ bits ∧ j * N < 2 ^ bits := fun j hj ↦ by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ cm) N] at this; constructor <;> omega
  have s4 := top_prefix (acc := acc) (add := add) (by omega) (by omega) had hax (by omega)
    (by omega) (fun j hj ↦ (hjN j hj).1) (fun j hj ↦ (hjN j hj).2)
    C1 C2 C3 C4 p1 p2 p3 e4 p4 he4
  -- the prepared words
  set u4 : (Nat × Nat) × Nat → Nat :=
    fun x : (Nat × Nat) × Nat ↦ topU4 bits N pb wb xw n ctrl x.2 x.1.1 x.1.2 with hu4d
  have hU := fun (x : (Nat × Nat) × Nat) q ↦ topU4_bit bits N pb wb xw n ctrl x.2 x.1.1 x.1.2 q
  have lt4 : ∀ x, u4 x < 2 ^ dim := fun x ↦ lt_of_bits (fun q hq ↦ by
    simp only [hu4d]
    rw [hU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)])
  -- statement 5
  have hmp : ∀ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm n, u4 x < 2 ^ dim ∧ inp5 (u4 x) = u4 x :=
    fun x _ ↦ ⟨lt4 x, hfix5 x.2 x.1.1 x.1.2⟩
  have hout5' : ∀ x, out5 (u4 x) =
      topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x) :=
    fun x ↦ hout5 x.2 x.1.1 x.1.2
  have hout0 : ∀ z, ∀ w ∈ R5,
      (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR z).testBit w = false := by
    intro z w hw
    have := hR5 w hw
    unfold topOut5
    rw [testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit]
  have s5 := m5.on_sum hR5lt (FormalRV.Audit.Shared.Runway.ixSet cm n) (fun _ ↦ topB4 cm n) u4 hmp
    (fun x _ w hw ↦ by rw [hout5']; exact hout0 _ w hw)
  beta_reduce at s5
  simp only [hout5'] at s5
  set ρ5 := c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2 (c_eval C1
    (word dim 0 * (word dim 0)ᴴ))))) with hρ5d
  have hρ5 : ρ5.PosSemidef := c_eval_psd_preserving _ _
    (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _
      (c_eval_psd_preserving _ _ (Matrix.posSemidef_self_mul_conjTranspose _)))))
  have f5 : forgetRest dim R5 ρ5 = (∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm n, topB4 cm n •
      word dim (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x))) *
      (∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm n, topB4 cm n •
        word dim (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x)))ᴴ := by
    rw [hρ5d, s4]
    exact s5
  -- statement 6
  have i6' : PairAction C6 id (BandSup dim xw n (iqftK wE nA nM)) := by
    rw [← iqftState_bandSup dim xw wE nA nM hnA]; exact i6
  have c6 := forget_comm_bandSup (iqftK wE nA nM) i6' R5 hR5lt
    (fun w hw ↦ Or.inr (by have := hR5 w hw; omega)) ρ5
  have s6 := i6'.on_sum (FormalRV.Audit.Shared.Runway.ixSet cm n) (fun _ ↦ topB4 cm n)
    (fun x ↦ topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x))
    (fun x _ ↦ ⟨topOut5_lt T (dim := dim) (by omega) (by omega) (by omega) (by omega) (lt4 x),
      rfl⟩)
  beta_reduce at s6
  set ρ6 := c_eval C6 ρ5 with hρ6d
  have hρ6 : ρ6.PosSemidef := c_eval_psd_preserving _ _ hρ5
  have f6 : forgetRest dim R5 ρ6 = v6 * v6ᴴ := by
    rw [hρ6d, c6, f5]
    exact s6
  -- the words of `v6` meet the measuring rows' admission and the scratch clears
  set L6 := zeroBandCells rb n ++ zeroBandCells (ctrl + 1 + MR) n ++
    zeroBandCells (ctrl + 1 + MR + n) (2 * bits + 1) ++ topZc bits az nZ acc add with hL6d
  have hL6lt : ∀ p ∈ L6, p.1 < dim := by
    intro p hp
    simp only [hL6d, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6pos : ∀ p ∈ L6, (rb ≤ p.1 ∧ p.1 < rb + n) ∨
      (ctrl + 1 + MR ≤ p.1 ∧ p.1 < ctrl + 1 + MR + n + (2 * bits + 1)) ∨
      (az ≤ p.1 ∧ p.1 < az + nZ) ∨ (acc ≤ p.1 ∧ p.1 < add + bits + 1) := by
    intro p hp
    simp only [hL6d, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6false : ∀ p ∈ L6, p.2 = false := by
    intro p hp
    simp only [hL6d, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> rfl
  have hcell : ∀ x v', Cells L6 (setRegN (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize
      MR (u4 x)) xw n v') := by
    intro x v' p hp
    rw [hL6false p hp]
    have hq := hL6pos p hp
    rw [testBit_setRegN, ite_eq_right (by omega)]
    unfold topOut5
    rw [testBit_setRegN]
    split_ifs with h1
    · exact Nat.zero_testBit _
    · unfold meQN maClrN
      rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega),
        testBit_setRegN, ite_eq_right (by omega), testBit_setRegN]
      split_ifs with h2
      · exact Nat.zero_testBit _
      · rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega)]
        simp only [hu4d]
        rw [hU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
  have hfix6 : cellsProj dim L6 * v6 = v6 := by
    simp only [v6, topV6, BandSup, Matrix.mul_sum, Matrix.mul_smul]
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
  have hm := top_meas (topZc bits az nZ acc add) (xw := xw) (rb := rb) (cb7 := ctrl + 1 + MR)
    (cb8 := ctrl + 1 + MR + n) (RW := RW) (ab := ab) hxr (by omega) (by omega) (by omega)
    (by omega)
    (fun p hp ↦ by
      have h1 : acc ≤ p.1 ∧ p.1 < add + bits + 1 ∨ az ≤ p.1 ∧ p.1 < az + nZ := by
        simp only [topZc, List.mem_append] at hp
        rcases hp with (hp | hp) | hp <;>
          obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩)
    C7 C8 ok7 ok8 a7 (by rw [hRW] at a8 ⊢; exact a8) ρ6 hρ6
    (by rw [hRW]; exact hL6ρ)
  obtain ⟨hev, hcl, htr, hpsd⟩ := hm
  have hdisE : ∀ w ∈ R5, ∀ q ∈ strideWires xw 1 n, q ≠ w := by
    intro w hw q hq
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_one _ _ _).mp hq
    have := hR5 w hw
    omega
  refine ⟨fun w hw ↦ ?_, hcl, ?_, hpsd⟩
  · rw [hev w hw, ← bandReadsProb_forgetRest_eq _ R5 hR5lt hdisE w ρ6, f6]
  · rw [htr, ← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim R5 hR5lt ρ6, f6]

#verify_clean top_chain

end FormalRV.Audit.SharedGadgets.FullState
