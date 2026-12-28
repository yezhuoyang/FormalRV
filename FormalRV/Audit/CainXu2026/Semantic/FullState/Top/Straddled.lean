import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Chain
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareStraddledModExp

/-!
# Cain–Xu straddled exponent: `nE` Hadamarded wires in a band of `nM·wE`

This module composes the eight top-level statements with the `nA + ehL` Hadamarded exponent wires on
the first wires of the modexp's `numMults·wExp` band. `top_word_actualS` shows that each modexp
output word is the generic loop's family at exponent width `nE`, `topV6S` is the state after the
per-bit inverse QFT with the modexp records forgotten, and `top_chainS` chains the eight statements,
each through its row.
-/

set_option autoImplicit false

/-! ## CainXu2026's straddled exponent: `nE` Hadamarded wires in a band of `nM·wE`

The source Hadamards `nE = nA + ehL` exponent wires; the mod-exp reads `nM = ceilDiv(nE, wE)`
windows of `wE` wires, the last one partly over wires of the band `[xw, xw + nM·wE)` that stay
clear. Only the `nE` exponent wires are copied and recorded, so the layout is GE2021's `TopGeom`
at width `nE`, with the band bounded apart. The mod-exp row's output words are the generic loop's
family `actualFamilyF` at exponent width `nE` (`top_word_actualS`), and the eight statements compose
with the per-bit inverse QFT over the `nE` wires and the exponent measurement of those `nE` wires
(`top_chainS`), the rest of the band staying clear. -/

namespace FormalRV.Audit.CainXu2026.CxTop

open FormalRV.Audit.Shared
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec (writeBits)
open FormalRV.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.SharedGadgets
open FormalRV.Audit.SharedGadgets.IQFT (iqftState)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.Shared.FullState FormalRV.Audit.SharedGadgets.FullState
open Matrix

/-- each mod-exp output word is the generic loop's family at exponent width `nE`: the exponent
is written on the band's first `nE` wires and read by the windows over the whole band -/
theorem top_word_actualS {dim bits cm N wE wM nM nW tSize pb wb az nZ xw ctrl cb MR nE : Nat}
    (T : Nat → Nat) (hN : 1 < N) (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ nW * wM)
    (hnw : nW * wM ≤ 2 * bits + 1) (hpw : pb + (2 * bits + 1) ≤ wb)
    (hwz : wb + (2 * bits + 1) ≤ az) (hze : az + nZ ≤ xw) (hxc : xw + nM * wE ≤ ctrl)
    (hcc : ctrl < cb) (hnE : nE ≤ nM * wE) (e j j' : Nat) (he : e < 2 ^ nE)
    (hj : j < 2 ^ cm) (hj' : j' < 2 ^ cm) :
    word dim (setRegN (meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize
        (topU4 bits N pb wb xw nE ctrl e j j')) cb MR 0) =
      f_to_vec dim (FormalRV.Audit.CainXu2026.HoareStraddledModExp.actualFamilyF bits cm N wE wM nW
      tSize pb wb xw nE nM T (FormalRV.Core.update (fun _ ↦ false) ctrl true)
        ((⟨e, he⟩, ⟨j, hj⟩), ⟨j', hj'⟩)) := by
  set B := nM * wE with hBd
  set U := topU4 bits N pb wb xw nE ctrl e j j' with hU
  have hjN : (j + 1) * N ≤ 2 ^ bits := le_trans (Nat.mul_le_mul_right N hj) (by linarith)
  have hj'N : (j' + 1) * N ≤ 2 ^ bits := le_trans (Nat.mul_le_mul_right N hj') (by linarith)
  have hx : 1 + j * N < 2 ^ bits := by rw [Nat.add_mul, Nat.one_mul] at hjN; omega
  have hy : j' * N < 2 ^ bits := by rw [Nat.add_mul, Nat.one_mul] at hj'N; omega
  have heB : e < 2 ^ B := lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) hnE)
  have hehi : ∀ i, nE ≤ i → e.testBit i = false := fun i hi ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) hi))
  have hUb := fun q ↦ topU4_bit bits N pb wb xw nE ctrl e j j' q
  have gP : getRegN U pb bits = 1 + j * N := getRegN_eq_of_bits hx (fun i hi ↦ by
    rw [hUb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 1; omega)
  have gW : getRegN U wb bits = j' * N := getRegN_eq_of_bits hy (fun i hi ↦ by
    rw [hUb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega)
  have gE : getRegN U xw B = e := getRegN_eq_of_bits heB (fun i hi ↦ by
    by_cases hin : i < nE
    · rw [hUb, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [hUb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hehi i (by omega)])
  set S := meSN T bits pb wb xw nM wE wM nW tSize nM U with hS
  have hSv : S = HoareLoadedStateValue.stateN bits wE wM (1 + j * N) (j' * N) e nW tSize T nM := by
    rw [hS, meSN, gP, gW, gE]
  set bg : Nat → Bool := FormalRV.Core.update (fun _ ↦ false) ctrl true with hbg
  have hbg1 : ∀ q, bg q = decide (q = ctrl) := fun q ↦ by
    by_cases h : q = ctrl
    · subst h; simp [hbg, FormalRV.Core.update_eq]
    · simp [hbg, h]
  set f0 := HoareLoadedNormalization.twoCosetBasis bits cm N pb wb xw nE bg (fun _ ↦ 1)
    (fun _ ↦ 0) ((⟨e, he⟩, ⟨j, hj⟩), ⟨j', hj'⟩) with hf0
  have hf0b : ∀ q, f0 q = if wb ≤ q ∧ q < wb + bits then (j' * N).testBit (q - wb)
      else if pb ≤ q ∧ q < pb + bits then (1 + j * N).testBit (q - pb)
      else if xw ≤ q ∧ q < xw + nE then e.testBit (q - xw) else decide (q = ctrl) := by
    intro q
    rw [hf0, HoareLoadedNormalization.twoCosetBasis, writeBits_one_apply, writeBits_one_apply,
      writeBits_one_apply, hbg1, Nat.zero_add]
  have hpb : ∀ i, i < nW * wM → f0 (pb + i) = (1 + j * N).testBit i := by
    intro i hi
    rw [hf0b, ite_eq_right (by omega)]
    by_cases hib : i < bits
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp; omega
  have hwb : ∀ i, i < nW * wM → f0 (wb + i) = (j' * N).testBit i := by
    intro i hi
    by_cases hib : i < bits
    · rw [hf0b, ite_eq_left (by omega)]; congr 1; omega
    · rw [hf0b, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp; omega
  have hexp : ∀ i, i < nM * wE → f0 (xw + i) = e.testBit i := by
    intro i hi
    rw [hf0b, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hin : i < nE
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), hehi i (by omega)]
      simp; omega
  have hfold := HoareLoadedStateAction.modexp_fold_words wE wM bits pb wb xw nM nW tSize e
    (1 + j * N) (j' * N) T f0 hcover (by omega) (by omega) hx hy hpb hwb hexp
  unfold word
  apply f_to_vec_congr
  intro q hq
  change _ = ((List.range nM).foldl
    (fun g m ↦ HoareLoadedModExp.multiplicationAction wE wM bits pb wb xw m nW tSize T g) f0) q
  have hQ : (setRegN (meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize U) cb MR 0).testBit q =
      if cb ≤ q ∧ q < cb + MR then false
      else if wb ≤ q ∧ q < wb + bits then (S / 2 ^ bits).testBit (q - wb)
      else if pb ≤ q ∧ q < pb + bits then (S % 2 ^ bits).testBit (q - pb)
      else if ctrl ≤ q ∧ q < ctrl + 1 then true
      else if az ≤ q ∧ q < az + nZ then false
      else if wb + bits ≤ q ∧ q < wb + bits + (bits + 1) then false
      else if pb + bits ≤ q ∧ q < pb + bits + (bits + 1) then false
      else U.testBit q := by
    simp only [meQN, maClrN, testBit_setRegN, Nat.zero_testBit]
    split_ifs <;> first | rfl | simp_all
  rw [hQ]
  by_cases h1 : cb ≤ q ∧ q < cb + MR
  · rw [ite_eq_left h1, HoareLoadedModExp.modexp_fold_off wE wM bits pb wb xw nW tSize q nM T
      (by omega) (by omega) (by omega), hf0b, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp; omega
  rw [ite_eq_right h1]
  by_cases h2 : wb ≤ q ∧ q < wb + bits
  · rw [ite_eq_left h2, hSv]
    have := hfold.2 (q - wb) (by omega)
    rw [show wb + (q - wb) = q by omega] at this
    rw [this]
  rw [ite_eq_right h2]
  by_cases h3 : pb ≤ q ∧ q < pb + bits
  · rw [ite_eq_left h3, hSv]
    have := hfold.1 (q - pb) (by omega)
    rw [show pb + (q - pb) = q by omega] at this
    rw [this]
  rw [ite_eq_right h3, HoareLoadedModExp.modexp_fold_off wE wM bits pb wb xw nW tSize q nM T
    (by omega) h3 h2, hf0b, ite_eq_right h2, ite_eq_right h3]
  by_cases h4 : ctrl ≤ q ∧ q < ctrl + 1
  · rw [ite_eq_left h4, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h4]
  by_cases h5 : az ≤ q ∧ q < az + nZ
  · rw [ite_eq_left h5, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h5]
  by_cases h6 : wb + bits ≤ q ∧ q < wb + bits + (bits + 1)
  · rw [ite_eq_left h6, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h6]
  by_cases h7 : pb + bits ≤ q ∧ q < pb + bits + (bits + 1)
  · rw [ite_eq_left h7, ite_eq_right (by omega)]; simp; omega
  rw [ite_eq_right h7, hUb, ite_eq_right h4]
  by_cases h8 : xw ≤ q ∧ q < xw + nE
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8, ite_eq_right h2, ite_eq_right h3]; simp; omega

#verify_clean top_word_actualS

/-- the state after the per-bit inverse QFT on the `nE` exponent wires, its mod-exp records
forgotten -/
noncomputable def topV6S (dim : Nat) (T : Nat → Nat)
    (bits cm N pb wb az nZ ctrl xw nM wE wM nW tSize MR nA nE : Nat) : Vec dim :=
  ∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm nE, topB4 cm nE • BandSup dim xw nE (iqftK 1 nA nE)
    (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR
      (topU4 bits N pb wb xw nE ctrl x.2 x.1.1 x.1.2))

/-- the eight statements, each through its row, with the exponent on the first `nE` wires of
the mod-exp's band. The mod-exp row is read through any row that fixes the prepared words and
writes `topOut5` of them (`hfix5`, `hout5`). -/
theorem top_chainS
    {dim bits cm N pb wb acc add az nZ xw rb ctrl wE wM nM nW tSize nA nE MR ab RW : Nat}
    (T : Nat → Nat) (G : TopGeom dim bits cm N pb wb acc add az nZ xw rb ctrl nE MR)
    (hband : xw + nM * wE ≤ rb) (hRW : RW = 2 * bits + 1) (hab : ab + RW ≤ ctrl + 1)
    (hnA : nA ≤ nE) (hnE : nE ≤ nM * wE)
    (C1 C2 C3 C4 C5 C6 C7 C8 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prepZeroN bits pb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits pb acc add z) pb bits (1 + j * N))))
    (p2 : PairAction C2 (fun z ↦ prepZeroN bits wb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits wb acc add z) wb bits (0 + j * N))))
    (p3 : PairAction C3 (fun z ↦ setRegN z xw nE 0)
      (fun z ↦ hadS nE • ∑ x ∈ Finset.range (2 ^ nE), word dim (setRegN z xw nE x)))
    (e4 : Nat → Nat) (p4 : PairAction C4 id (fun z ↦ word dim (e4 z)))
    (he4 : ∀ z, z.testBit ctrl = false → e4 z = setRegN z ctrl 1 1)
    (inp5 out5 : Nat → Nat)
    (m5 : MargAction C5 inp5 (restWires dim (gapWires dim (ctrl + 1) (ctrl + 1 + MR))) out5)
    (hfix5 : ∀ e j j', inp5 (topU4 bits N pb wb xw nE ctrl e j j') =
      topU4 bits N pb wb xw nE ctrl e j j')
    (hout5 : ∀ e j j', out5 (topU4 bits N pb wb xw nE ctrl e j j') =
      topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR
        (topU4 bits N pb wb xw nE ctrl e j j'))
    (i6 : PairAction C6 id (iqftState dim xw 1 nA nE))
    (ok7 : ComOK C7)
    (a7 : ∀ z, z < 2 ^ dim →
      c_eval C7 (word dim (emPN rb (ctrl + 1 + MR) nE z) *
        (word dim (emPN rb (ctrl + 1 + MR) nE z))ᴴ) =
      word dim (emQN xw rb (ctrl + 1 + MR) nE z) *
        (word dim (emQN xw rb (ctrl + 1 + MR) nE z))ᴴ)
    (ok8 : ComOK C8)
    (a8 : ∀ z, z < 2 ^ dim →
      c_eval C8 (word dim (roPN (ctrl + 1 + MR + nE) RW z) *
        (word dim (roPN (ctrl + 1 + MR + nE) RW z))ᴴ) =
      word dim (roQN ab (ctrl + 1 + MR + nE) RW z) *
        (word dim (roQN ab (ctrl + 1 + MR + nE) RW z))ᴴ) :
    let ρ8 := c_eval C8 (c_eval C7 (c_eval C6 (c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2
      (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))))))
    let v6 := topV6S dim T bits cm N pb wb az nZ ctrl xw nM wE wM nW tSize MR nA nE
    (∀ w, w < 2 ^ nE →
      bandReadsProb dim (strideWires (ctrl + 1 + MR) 1 nE) w ρ8 =
        bandReadsProb dim (strideWires xw 1 nE) w (v6 * v6ᴴ)) ∧
    satCells dim (zeroBandCells xw nE ++
      (zeroBandCells (xw + nE) (nM * wE - nE) ++ topZc bits az nZ acc add)) ρ8 ∧
    Matrix.trace ρ8 = Matrix.trace (v6 * v6ᴴ) ∧ ρ8.PosSemidef := by
  intro ρ8 v6
  set B := nM * wE with hBd
  have ⟨hb, hN, hcap, hn, hpw, hwz, hza, had, hax, hxr, hrc, hfit⟩ := G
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
    fun x : (Nat × Nat) × Nat ↦ topU4 bits N pb wb xw nE ctrl x.2 x.1.1 x.1.2 with hu4d
  have hU := fun (x : (Nat × Nat) × Nat) q ↦ topU4_bit bits N pb wb xw nE ctrl x.2 x.1.1 x.1.2 q
  have lt4 : ∀ x, u4 x < 2 ^ dim := fun x ↦ lt_of_bits (fun q hq ↦ by
    simp only [hu4d]
    rw [hU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)])
  -- statement 5
  have hmp : ∀ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm nE, u4 x < 2 ^ dim ∧ inp5 (u4 x) = u4 x :=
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
  have s5 := m5.on_sum hR5lt (FormalRV.Audit.Shared.Runway.ixSet cm nE) (fun _ ↦ topB4 cm nE) u4 hmp
    (fun x _ w hw ↦ by rw [hout5']; exact hout0 _ w hw)
  beta_reduce at s5
  simp only [hout5'] at s5
  set ρ5 := c_eval C5 (c_eval C4 (c_eval C3 (c_eval C2 (c_eval C1
    (word dim 0 * (word dim 0)ᴴ))))) with hρ5d
  have hρ5 : ρ5.PosSemidef := c_eval_psd_preserving _ _
    (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _
      (c_eval_psd_preserving _ _ (Matrix.posSemidef_self_mul_conjTranspose _)))))
  have f5 : forgetRest dim R5 ρ5 = (∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm nE, topB4 cm nE •
      word dim (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x))) *
      (∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm nE, topB4 cm nE •
        word dim (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR (u4 x)))ᴴ := by
    rw [hρ5d, s4]
    exact s5
  -- statement 6
  have i6' : PairAction C6 id (BandSup dim xw nE (iqftK 1 nA nE)) := by
    have h := iqftState_bandSup dim xw 1 nA nE (by omega)
    rw [Nat.mul_one] at h
    rw [← h]
    exact i6
  have c6 := forget_comm_bandSup (iqftK 1 nA nE) i6' R5 hR5lt
    (fun w hw ↦ Or.inr (by have := hR5 w hw; omega)) ρ5
  have s6 := i6'.on_sum (FormalRV.Audit.Shared.Runway.ixSet cm nE) (fun _ ↦ topB4 cm nE)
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
  set Zc := zeroBandCells (xw + nE) (B - nE) ++ topZc bits az nZ acc add with hZcd
  set L6 := zeroBandCells rb nE ++ zeroBandCells (ctrl + 1 + MR) nE ++
    zeroBandCells (ctrl + 1 + MR + nE) (2 * bits + 1) ++ Zc with hL6d
  have hL6lt : ∀ p ∈ L6, p.1 < dim := by
    intro p hp
    simp only [hL6d, hZcd, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6pos : ∀ p ∈ L6, (rb ≤ p.1 ∧ p.1 < rb + nE) ∨
      (ctrl + 1 + MR ≤ p.1 ∧ p.1 < ctrl + 1 + MR + nE + (2 * bits + 1)) ∨
      (xw + nE ≤ p.1 ∧ p.1 < xw + B) ∨
      (az ≤ p.1 ∧ p.1 < az + nZ) ∨ (acc ≤ p.1 ∧ p.1 < add + bits + 1) := by
    intro p hp
    simp only [hL6d, hZcd, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
  have hL6false : ∀ p ∈ L6, p.2 = false := by
    intro p hp
    simp only [hL6d, hZcd, topZc, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp | (hp | hp) | hp <;>
      obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> rfl
  have hcell : ∀ x v', Cells L6 (setRegN (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize
      MR (u4 x)) xw nE v') := by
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
    simp only [v6, topV6S, BandSup, Matrix.mul_sum, Matrix.mul_smul]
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
  have hm := top_meas Zc (xw := xw) (rb := rb) (cb7 := ctrl + 1 + MR)
    (cb8 := ctrl + 1 + MR + nE) (RW := RW) (ab := ab) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (fun p hp ↦ by
      have h1 : (xw + nE ≤ p.1 ∧ p.1 < xw + B) ∨ acc ≤ p.1 ∧ p.1 < add + bits + 1 ∨
          az ≤ p.1 ∧ p.1 < az + nZ := by
        simp only [hZcd, topZc, List.mem_append] at hp
        rcases hp with hp | (hp | hp) | hp <;>
          obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;> omega
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩)
    C7 C8 ok7 ok8 a7 (by rw [hRW] at a8 ⊢; exact a8) ρ6 hρ6
    (by rw [hRW]; exact hL6ρ)
  obtain ⟨hev, hcl, htr, hpsd⟩ := hm
  have hdisE : ∀ w ∈ R5, ∀ q ∈ strideWires xw 1 nE, q ≠ w := by
    intro w hw q hq
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_one _ _ _).mp hq
    have := hR5 w hw
    omega
  refine ⟨fun w hw ↦ ?_, hcl, ?_, hpsd⟩
  · rw [hev w hw, ← bandReadsProb_forgetRest_eq _ R5 hR5lt hdisE w ρ6, f6]
  · rw [htr, ← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim R5 hR5lt ρ6, f6]

#verify_clean top_chainS

end FormalRV.Audit.CainXu2026.CxTop
