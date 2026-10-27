import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupSemantic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `unaryQROMSegCoh`: the gadget's own cells

One level is `CCX`, the upper half, `CX`, the lower half, `CX`, then a measure-uncompute cell:
`H` on the ancilla, measure it, and on `1` apply `CZ(ctrl, addr)` (as `H; CX; H`) and reset the
ancilla. The cell is the release cell already used for the phase-up, with a `CZ` phase. The
`d = 0` leaf XORs the table entry into the position wires under the control. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg bodyComg)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open GEWordContract
open Matrix

section UQCells

/-! ### Gate word maps -/

def ccxN (a b t z : Nat) : Nat := if z.testBit a && z.testBit b then z ^^^ 2 ^ t else z

def cxN (a t z : Nat) : Nat := if z.testBit a then z ^^^ 2 ^ t else z

theorem ccxN_ne {a b t z q : Nat} (h : q ≠ t) : (ccxN a b t z).testBit q = z.testBit q := by
  unfold ccxN
  split <;> simp [xor_pow_bit, Ne.symm h]

theorem ccxN_at (a b t z : Nat) :
    (ccxN a b t z).testBit t = xor (z.testBit t) (z.testBit a && z.testBit b) := by
  unfold ccxN
  cases h : (z.testBit a && z.testBit b) <;> simp [xor_pow_bit]

theorem cxN_ne {a t z q : Nat} (h : q ≠ t) : (cxN a t z).testBit q = z.testBit q := by
  unfold cxN
  split <;> simp [xor_pow_bit, Ne.symm h]

theorem cxN_at (a t z : Nat) : (cxN a t z).testBit t = xor (z.testBit t) (z.testBit a) := by
  unfold cxN
  cases h : z.testBit a <;> simp [xor_pow_bit]

theorem ccxN_lt {dim a b t z : Nat} (hz : z < 2 ^ dim) (ht : t < dim) : ccxN a b t z < 2 ^ dim := by
  unfold ccxN; split
  · exact xor_pow_lt hz ht
  · exact hz

theorem cxN_lt {dim a t z : Nat} (hz : z < 2 ^ dim) (ht : t < dim) : cxN a t z < 2 ^ dim := by
  unfold cxN; split
  · exact xor_pow_lt hz ht
  · exact hz

theorem getRegN_ccxN {a b t z base k : Nat} (h : base + k ≤ t ∨ t < base) :
    getRegN (ccxN a b t z) base k = getRegN z base k :=
  getRegN_congr (fun j hj ↦ ccxN_ne (by omega))

theorem getRegN_cxN {a t z base k : Nat} (h : base + k ≤ t ∨ t < base) :
    getRegN (cxN a t z) base k = getRegN z base k :=
  getRegN_congr (fun j hj ↦ cxN_ne (by omega))

theorem ccx_gate_bits (a b t z q : Nat) :
    FormalRV.Arithmetic.Gate.applyNat (Gate.CCX a b t) (Nat.testBit z) q =
      (ccxN a b t z).testBit q := by
  show update (Nat.testBit z) t (xor (Nat.testBit z t) (Nat.testBit z a && Nat.testBit z b)) q = _
  by_cases hq : q = t
  · subst hq; rw [update_eq, ccxN_at]
  · rw [update_neq _ _ _ _ hq, ccxN_ne hq]

theorem ccx_pairAction {dim a b t : Nat} (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    PairAction (Com.embedU (BaseUCom.CCX a b t) : BaseCom dim) id
      (fun z ↦ word dim (ccxN a b t z)) := by
  have hg : (Com.embedU (BaseUCom.CCX a b t) : BaseCom dim) = gateCom dim (Gate.CCX a b t) := rfl
  rw [hg]
  exact gate_pairAction dim _ (by simp only [FormalRV.Arithmetic.Gate.WellTyped]; omega) _
    (fun z q _ ↦ ccx_gate_bits a b t z q)

theorem cx_pairAction {dim a t : Nat} (ha : a < dim) (ht : t < dim) (hat : a ≠ t) :
    PairAction (Com.embedU (BaseUCom.CNOT a t) : BaseCom dim) id
      (fun z ↦ word dim (cxN a t z)) := by
  have hg : (Com.embedU (BaseUCom.CNOT a t) : BaseCom dim) = gateCom dim (Gate.CX a t) := rfl
  rw [hg]
  exact gate_pairAction dim (Gate.CX a t) ⟨ha, ht, hat⟩ _ (fun z q _ ↦ cx_gate_bits a t z q)

/-! ### The measure-uncompute cell -/

/-- the cell's input: the ancilla holds `ctrl ∧ addr`, the record is clear -/
def cellPreN (q ct ad r z : Nat) : Nat :=
  setRegN (setRegN z q 1 (bitN z ct * bitN z ad)) r 1 0

/-- `CZ(ct, ad)` as the gadget writes it -/
noncomputable def hcxhCom (dim ct ad : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad)) (Com.embedU (BaseUCom.H ad)))

/-- the lowered cell is the release cell around `CZ` -/
theorem blockComg_eval (dim q ct ad r : Nat) (ρ : DensityMat dim) :
    c_eval (blockComg dim q ct ad r) ρ = c_eval (relCell (hcxhCom dim ct ad) q r) ρ := rfl

theorem hcxh_outer {dim ct ad : Nat} (hct : ct < dim) (had : ad < dim) (hne : ct ≠ ad)
    (a b : Nat → Bool) :
    c_eval (hcxhCom dim ct ad) (outerOf dim a b) =
      ((if a ct && a ad then (-1 : ℂ) else 1) * star (if b ct && b ad then (-1 : ℂ) else 1)) •
        outerOf dim a b := by
  have hU : ∀ f : Nat → Bool, uc_eval (BaseUCom.H ad : BaseUCom dim) *
      (uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim) *
        (uc_eval (BaseUCom.H ad : BaseUCom dim) * f_to_vec dim f)) =
      (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec dim f := by
    intro f
    rw [← FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim ct ad hct had hne f]
    show _ = (uc_eval (BaseUCom.H ad : BaseUCom dim) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
      * uc_eval (BaseUCom.H ad : BaseUCom dim)) * f_to_vec dim f
    simp only [Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.H ad)) (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
      (c_eval (Com.embedU (BaseUCom.H ad)) (f_to_vec dim a * (f_to_vec dim b)ᴴ))) = _
  simp only [c_eval_embedU]
  have e : ∀ (M N : Square dim) (u v : Vec dim), M * (N * (M * (u * vᴴ) * Mᴴ) * Nᴴ) * Mᴴ =
      (M * (N * (M * u))) * (M * (N * (M * v)))ᴴ := by
    intro M N u v; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hU a, hU b, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem cellPre_bits {q ct ad r z : Nat} (hqr : q ≠ r) (hqc : q ≠ ct) (hqa : q ≠ ad)
    (hrc : r ≠ ct) (hra : r ≠ ad) :
    (cellPreN q ct ad r z).testBit r = false ∧
    (cellPreN q ct ad r z).testBit q = (z.testBit ct && z.testBit ad) ∧
    (cellPreN q ct ad r z).testBit ct = z.testBit ct ∧
    (cellPreN q ct ad r z).testBit ad = z.testBit ad := by
  unfold cellPreN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit]
  · rw [testBit_setRegN_out (by omega), testBit_setRegN_in (by omega) (by omega), Nat.sub_self]
    unfold bitN; cases z.testBit ct <;> cases z.testBit ad <;> rfl
  · rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]
  · rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]

/-- **The cell, as a measuring row.** On admitted words it clears the ancilla coherently; the
record is a fair bit, forgotten. -/
theorem cell_margAction {dim q ct ad r : Nat} (hq : q < dim) (hr : r < dim) (hct : ct < dim)
    (had : ad < dim) (hqr : q ≠ r) (hqc : q ≠ ct) (hqa : q ≠ ad) (hrc : r ≠ ct) (hra : r ≠ ad)
    (hca : ct ≠ ad) :
    MargAction (blockComg dim q ct ad r) (cellPreN q ct ad r)
      (restWires dim (gapWires dim r (r + 1)))
      (fun z ↦ setRegN (setRegN z q 1 0) r 1 0) := by
  let ω : (Nat → Bool) → ℂ := fun a ↦ if a ct && a ad then -1 else 1
  have hωq : ∀ a v, ω (update a q v) = ω a := fun a v ↦ by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [update_neq _ _ _ _ (Ne.symm hqc), update_neq _ _ _ _ (Ne.symm hqa)]
  have hωr : ∀ a v, ω (update a r v) = ω a := fun a v ↦ by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [update_neq _ _ _ _ (Ne.symm hrc), update_neq _ _ _ _ (Ne.symm hra)]
  have hfv : ∀ z, ω (Nat.testBit (cellPreN q ct ad r z)) =
      if (cellPreN q ct ad r z).testBit q then -1 else 1 := fun z ↦ by
    obtain ⟨_, h2, h3, h4⟩ := cellPre_bits (z := z) hqr hqc hqa hrc hra
    show (if _ then _ else _) = _
    rw [h2, h3, h4]
  have hbits : ∀ z w, w < dim → update (Nat.testBit (cellPreN q ct ad r z)) q false w =
      (setRegN (setRegN z q 1 0) r 1 0).testBit w := by
    intro z w _
    by_cases hw : w = q
    · rw [hw, update_eq, testBit_setRegN_out (by omega), testBit_setRegN_in (by omega) (by omega),
        Nat.zero_testBit]
    · rw [update_neq _ _ _ _ hw]
      unfold cellPreN
      simp only [testBit_setRegN]
      split_ifs <;> first | rfl | omega | simp
  intro z z' _ _
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim [r]
    (restWires dim (gapWires dim r (r + 1)))
    (fun w hw ↦ by
      rw [List.mem_singleton] at hw
      exact (mem_gapRest (by omega) _).mpr ⟨by omega, by omega⟩)
    (outerOf dim (update (Nat.testBit (cellPreN q ct ad r z)) q false)
      (update (Nat.testBit (cellPreN q ct ad r z')) q false))
  rw [List.length_singleton, pow_one] at hmix
  rw [word_outer, blockComg_eval, relCell_pair (ω := ω) hq hr hqr (hcxh_outer hct had hca) hωq
      hωr _ _ (cellPre_bits (z := z) hqr hqc hqa hrc hra).1
      (cellPre_bits (z := z') hqr hqc hqa hrc hra).1 (hfv z) (hfv z'), hmix]
  congr 1
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z),
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z')]

/-! ### The `d = 0` table leaf -/

def leafStep (W pb ps sl ss ctl t k z : Nat) : Nat :=
  if t.testBit (W - 1 - k) && z.testBit ctl then z ^^^ 2 ^ posWireN pb ps sl ss (W - 1 - k)
  else z

noncomputable def leafCell (dim W pb ps sl ss ctl t k : Nat) : BaseCom dim :=
  if t.testBit (W - 1 - k) then Com.embedU (BaseUCom.CNOT ctl (posWireN pb ps sl ss (W - 1 - k)))
  else Com.cskip

theorem leaf_fold_bits {W pb ps sl ss ctl t : Nat} (hinj : PosInj pb ps sl ss W)
    (hctl : ∀ m, m < W → posWireN pb ps sl ss m ≠ ctl) (z : Nat) :
    ∀ n, n ≤ W →
      (∀ i, i < W → (foldWord (leafStep W pb ps sl ss ctl t) n z).testBit (posWireN pb ps sl ss i)
        = xor (z.testBit (posWireN pb ps sl ss i))
            (decide (W - n ≤ i) && t.testBit i && z.testBit ctl)) ∧
      (∀ q, (∀ i, i < W → q ≠ posWireN pb ps sl ss i) →
        (foldWord (leafStep W pb ps sl ss ctl t) n z).testBit q = z.testBit q) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ ?_, fun q _ ↦ rfl⟩
    show z.testBit _ = _
    simp [show ¬ (W ≤ i) by omega]
  | succ n ih =>
    intro hn
    obtain ⟨ihp, iho⟩ := ih (by omega)
    have hc : (foldWord (leafStep W pb ps sl ss ctl t) n z).testBit ctl = z.testBit ctl :=
      iho ctl (fun i hi he ↦ hctl i hi he.symm)
    refine ⟨fun i hi ↦ ?_, fun q hq ↦ ?_⟩
    · rw [foldWord_succ]
      set y := foldWord (leafStep W pb ps sl ss ctl t) n z with hy
      unfold leafStep
      rw [hc]
      by_cases hin : i = W - 1 - n
      · subst hin
        split
        · rename_i hcond
          rw [xor_pow_bit, ihp _ hi, decide_eq_true rfl]
          simp only [Bool.and_eq_true] at hcond
          rw [hcond.1, hcond.2]
          simp [show ¬ (W - n ≤ W - 1 - n) by omega, show W - (n + 1) ≤ W - 1 - n by omega]
        · rename_i hcond
          rw [ihp _ hi]
          simp only [Bool.and_eq_true, not_and] at hcond
          by_cases h1 : t.testBit (W - 1 - n) = true
          · have h2 := hcond h1
            simp [h2]
          · simp [h1]
      · have hne : posWireN pb ps sl ss (W - 1 - n) ≠ posWireN pb ps sl ss i :=
          hinj _ _ (by omega) hi (Ne.symm hin)
        have hd : decide (W - (n + 1) ≤ i) = decide (W - n ≤ i) :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        split
        · rw [xor_pow_bit, decide_eq_false hne, Bool.xor_false, ihp _ hi, hd]
        · rw [ihp _ hi, hd]
    · rw [foldWord_succ]
      set y := foldWord (leafStep W pb ps sl ss ctl t) n z with hy
      unfold leafStep
      split
      · rw [xor_pow_bit, decide_eq_false (fun he ↦ hq _ (by omega) he.symm), Bool.xor_false,
          iho q hq]
      · exact iho q hq

theorem leaf_fold_eq {W pb ps sl ss ctl t : Nat} (hinj : PosInj pb ps sl ss W)
    (hctl : ∀ m, m < W → posWireN pb ps sl ss m ≠ ctl) (z : Nat) :
    foldWord (leafStep W pb ps sl ss ctl t) W z = posXorN pb ps sl ss z (bitN z ctl * t) W := by
  obtain ⟨hp, ho⟩ := leaf_fold_bits (t := t) hinj hctl z W le_rfl
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ i, i < W ∧ q = posWireN pb ps sl ss i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [hp i hi, testBit_posXorN_at _ _ _ _ _ _ W i hinj hi, bitN_mul_bit]
    simp
  · push_neg at hq
    rw [ho q hq, testBit_posXorN_off _ _ _ _ _ _ W q hq]

/-- the leaf's own gates: the entry is XORed into the position wires under the control -/
theorem leaf_pairAction {dim W pb ps sl ss ctl t : Nat} (hinj : PosInj pb ps sl ss W)
    (hctl : ∀ m, m < W → posWireN pb ps sl ss m ≠ ctl) (hcd : ctl < dim)
    (hpd : ∀ m, m < W → posWireN pb ps sl ss m < dim) :
    PairAction ((List.range W).foldl (fun acc k ↦ Com.useq acc (leafCell dim W pb ps sl ss ctl t k))
      Com.cskip) id (fun z ↦ word dim (posXorN pb ps sl ss z (bitN z ctl * t) W)) := by
  have hloop := PairAction.range (leafCell dim W pb ps sl ss ctl t) (leafStep W pb ps sl ss ctl t) W
    (fun k hk ↦ by
      unfold leafCell
      cases hb : t.testBit (W - 1 - k)
      · have : leafStep W pb ps sl ss ctl t k = id := by
          funext z; unfold leafStep; rw [hb]; rfl
        rw [this]
        exact PairAction.skip dim
      · have e : leafStep W pb ps sl ss ctl t k = cxN ctl (posWireN pb ps sl ss (W - 1 - k)) := by
          funext z; unfold leafStep cxN; rw [hb]; rfl
        rw [e]
        exact cx_pairAction hcd (hpd _ (by omega)) (fun he ↦ hctl _ (by omega) he.symm))
    (fun k z hk hz ↦ by
      unfold leafStep
      split
      · exact xor_pow_lt hz (hpd _ (by omega))
      · exact hz)
  exact hloop.congr (fun z _ ↦ by rw [leaf_fold_eq hinj hctl])

#verify_clean cell_margAction
#verify_clean leaf_pairAction

end UQCells

end GEFullStatePilot
