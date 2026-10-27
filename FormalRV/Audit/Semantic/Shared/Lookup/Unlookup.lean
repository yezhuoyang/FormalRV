import FormalRV.Audit.Semantic.Shared.Lookup.FlatQROM
import FormalRV.Audit.Semantic.Shared.Lookup.PhaseLeaf
import FormalRV.Audit.Semantic.Shared.Lookup.UnaryReg
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Core.ParityRelease
import FormalRV.QParamSpec.Basis.Arithmetic.MxLCFold

/-!
# The measured unlookup with a unary phase lookup

Gouzien and Sangouard's measured unlookup: the looked-up register is measured in the `X` basis
into fresh records (GE2021's `relLoop0`); the low address bits are encoded one-hot
(`unaryInitCom`); a flat unary iteration over the high address bits applies, for the visited
entry, `CZ(c, u_j)` once per record reading `1` among those the entry selects (the phase leaf);
the unary register is released (`unaryDeinitCom`).  Each record flip changes the phase by the
looked-up bit it measured, so the sign each branch picked up in the measurement cancels, and the
register is cleared coherently (`unlookup_pair`, by GE2021's `relLoopParL_pair`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.UnaryQROM

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.ParityGridPair (ind)
open FormalRV.Examples.Lookup.SegCohGeneric (mix mix_add mix_smul mix_xConj mix_append XCov XCov_X XCov_useq
  XCov_CNOT XCov_CCX cEval_mix)
open FormalRV.Examples.Lookup.ListDriver (xConj xConj_smul)
open FormalRV.QParamSpec.Hoare (XCov_comAsc)
open FormalRV.QParam.ExE (comAsc)
open GEWordContract (relLoop0 relLoopParL_pair recs relCell0 relCell0_xcov)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (phAct phAct_off)

/-! ## The phase on a one-hot register -/

section OneHot

variable (msk : Nat → Nat → Nat → Bool) (W cb uB : Nat)

/-- the parity count of entry `(b, e)` on the records -/
def recCount (b e : Nat) (F : Nat → Bool) : Nat :=
  ∑ i ∈ Finset.range W, ind (msk b e i && F (cb + i))

variable {msk W cb uB}

/-- ★ on a register one-hot at `e`, the phase leaf's count reads entry `e` only -/
theorem phaseCount_onehot {n e b : Nat} (he : e < n) (F ν : Nat → Bool)
    (hν : ∀ j, j < n → ν j = (j == e))
    (hoff : ∀ i, i < W → cb + i < uB ∨ uB + n ≤ cb + i) :
    phaseCount msk W cb uB n b (oneLab uB n F ν) = recCount msk W cb b e F := by
  unfold phaseCount recCount
  rw [Finset.sum_eq_single e]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [oneLab_off (hoff i (Finset.mem_range.mp hi)), oneLab_in he, hν e he]
    simp
  · intro j hj hje
    apply Finset.sum_eq_zero
    intro i _
    rw [oneLab_in (Finset.mem_range.mp hj), hν j (Finset.mem_range.mp hj)]
    simp [hje, ind]
  · intro h; exact absurd (Finset.mem_range.mpr he) h

/-- flipping record `j` flips the phase by the entry's bit `j` -/
theorem recCount_flip {b e j : Nat} (hj : j < W) (F : Nat → Bool) :
    (-1 : ℂ) ^ recCount msk W cb b e (update F (cb + j) (!F (cb + j))) =
      (if msk b e j then -1 else 1) * (-1 : ℂ) ^ recCount msk W cb b e F := by
  unfold recCount
  have hmem : j ∈ Finset.range W := Finset.mem_range.mpr hj
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ i ∈ (Finset.range W).erase j, ind (msk b e i && update F (cb + j) (!F (cb + j)) (cb + i)) =
      ∑ i ∈ (Finset.range W).erase j, ind (msk b e i && F (cb + i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [update_neq _ _ _ _ (by have := Finset.ne_of_mem_erase hi; omega)]
  rw [hrest, update_eq, pow_add, pow_add]
  cases msk b e j <;> cases F (cb + j) <;> simp [ind]

end OneHot

/-! ## The phase command after the measurement -/

section Phase

variable {dim : Nat} (W cbm aB L uB : Nat) (aw : Nat → Nat) (anc msb D : Nat)
  (rec : Nat → Nat → Nat) (cbd : Nat) (v : Nat → Nat)

/-- the phase leaf's mask: record `i` for entry `(b, j)` is the table's bit `i` at `j + 2^L b` -/
def unlMask (b j i : Nat) : Bool := (v (j + 2 ^ L * b)).testBit i

/-- ★ the unlookup's phase command: encode the low address, sweep the high address with the phase
leaf, release the encoding -/
noncomputable def unlPhaseCom : BaseCom dim :=
  Com.useq (unaryInitCom aB uB L)
    (Com.useq (flatCom aw anc msb D (phaseLeaf (unlMask L v) W cbm uB (2 ^ L)) rec)
      (unaryDeinitCom aB uB L cbd))

/-- the sweep's records -/
abbrev sweepRecs : List Nat := splitRecs (flatRecOf D rec) D 0

/-- the labels the phase command is read on: register, ladder and records clear -/
def UClean (F : Nat → Bool) : Prop :=
  (∀ q, q < 2 ^ L → F (uB + q) = false) ∧ (∀ j, j < D → F (anc + j) = false) ∧
    (∀ w ∈ sweepRecs D rec, F w = false) ∧ (∀ w ∈ deinitRecs L cbd L, F w = false)

/-- the label the sweep sees: the register one-hot at the low address -/
abbrev hotLab (F : Nat → Bool) : Nat → Bool := oneLab uB (2 ^ L) F (uVal aB F L 0)

/-- the phase the command leaves on a label -/
noncomputable def unlOmega (F : Nat → Bool) : ℂ :=
  phasePhi (unlMask L v) W cbm uB (2 ^ L) (splitAddr aw D msb (hotLab aB L uB F)) (hotLab aB L uB F)

/-- The unlookup's wires. -/
structure UnlGeom : Prop where
  ug : UGeom dim aB uB L cbd
  q1 : QGeom (dim := dim) aw anc (flatRecOf D rec) (phaseTgt W cbm uB (2 ^ L)) D msb (2 ^ D) 0
  q2 : QGeom (dim := dim) aw anc (flatRecOf D rec) (phaseTgt W cbm uB (2 ^ L)) D msb 0
    (0 + 2 ^ D - 1)
  disj : ∀ w ∈ recsOf (flatRecOf D rec) D (2 ^ D) 0, w ∉ recsOf (flatRecOf D rec) D 0 (0 + 2 ^ D - 1)
  hW : cbm + W ≤ dim
  recm_u : ∀ i, i < W → cbm + i < uB ∨ uB + 2 ^ L ≤ cbm + i
  sweep_off : ∀ w ∈ sweepRecs D rec, (w < uB ∨ uB + 2 ^ L ≤ w) ∧ (w < aB ∨ aB + L ≤ w) ∧
    (w < cbd ∨ cbd + 2 ^ L ≤ w)
  anc_u : ∀ j, j < D → anc + j < uB ∨ uB + 2 ^ L ≤ anc + j
  aw_u : ∀ i, i < D → aw i < uB ∨ uB + 2 ^ L ≤ aw i
  msb_u : msb < uB ∨ uB + 2 ^ L ≤ msb

variable {W cbm aB L uB aw anc msb D rec cbd}

theorem unaryDeinit_xcov (Ug : UGeom dim aB uB L cbd) {w : Nat} (hw : w < dim)
    (hwa : w < aB ∨ aB + L ≤ w) (hwu : w < uB ∨ uB + 2 ^ L ≤ w)
    (hwr : w < cbd ∨ cbd + 2 ^ L ≤ w) : XCov dim w (unaryDeinitCom (dim := dim) aB uB L cbd) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine FormalRV.Examples.Lookup.SegCohGeneric.XCov_useq dim w _ _
    (XCov_comAsc _ L (fun jj hjj ↦ XCov_comAsc _ _ (fun p hp ↦ ?_))) (XCov_X dim w uB (by omega))
  have hb := dRec_lt_band (cb := cbd) hjj hp
  exact deinitCell_xcov Ug hjj hp hw hwa hwu (by omega)

/-- ★★ **the phase command on a pair of clean labels with equal records**: the label's phase, and
the sweep's and the release's records mixed; nothing else moves -/
theorem unlPhase_pair (Gm : UnlGeom (dim := dim) W cbm aB L uB aw anc msb D rec cbd)
    (F G : Nat → Bool) (hFG : RecAgree W cbm F G)
    (hF : UClean L uB anc D rec cbd F) (hG : UClean L uB anc D rec cbd G) :
    c_eval (unlPhaseCom (dim := dim) W cbm aB L uB aw anc msb D rec cbd v) (outerOf dim F G) =
      (unlOmega W cbm aB L uB aw msb D v F * star (unlOmega W cbm aB L uB aw msb D v G)) •
        ((1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (sweepRecs D rec)
          ((1 / 2 : ℂ) ^ (deinitRecs L cbd L).length • mix dim (deinitRecs L cbd L)
            (outerOf dim F G))) := by
  have ⟨ha, hu, hr, hau, har, hur⟩ := Gm.ug
  have hoffF : ∀ (H : Nat → Bool) w, (w < uB ∨ uB + 2 ^ L ≤ w) → hotLab aB L uB H w = H w :=
    fun H w hw ↦ oneLab_off hw
  have hlt : ∀ w ∈ sweepRecs D rec, w < dim := fun w hw ↦
    (List.mem_append.mp hw).elim (Gm.q1.rec_lt w) (Gm.q2.rec_lt w)
  have hRA : RecAgree W cbm (hotLab aB L uB F) (hotLab aB L uB G) := fun i hi ↦ by
    rw [hoffF F _ (Gm.recm_u i hi), hoffF G _ (Gm.recm_u i hi)]; exact hFG i hi
  simp only [unlPhaseCom, c_eval_useq]
  rw [unaryInit_pair hau ha hu F G hF.1 hG.1,
    flat_eq_split aw anc msb D (phaseLeaf (unlMask L v) W cbm uB (2 ^ L)) rec 0,
    phaseSplit_pair aw anc (flatRecOf D rec) Gm.hW hu Gm.q1 Gm.q2 Gm.disj _ _ hRA
      (fun j hj ↦ by rw [hoffF F _ (Gm.anc_u j hj)]; exact hF.2.1 j hj)
      (fun j hj ↦ by rw [hoffF G _ (Gm.anc_u j hj)]; exact hG.2.1 j hj)
      (fun w hw ↦ by rw [hoffF F _ (Gm.sweep_off w hw).1]; exact hF.2.2.1 w hw)
      (fun w hw ↦ by rw [hoffF G _ (Gm.sweep_off w hw).1]; exact hG.2.2.1 w hw),
    c_eval_smul, c_eval_smul,
    cEval_mix dim _ (sweepRecs D rec) _ _ (fun w hw ↦ unaryDeinit_xcov Gm.ug (hlt w hw)
        (Gm.sweep_off w hw).2.1 (Gm.sweep_off w hw).1 (Gm.sweep_off w hw).2.2)
      (unaryDeinit_pair Gm.ug F G hF.1 hG.1 hF.2.2.2 hG.2.2.2)]
  rw [smul_comm]
  rfl

end Phase

/-! ## The measured unlookup -/

section Unlookup

variable {dim : Nat} (pos : Nat → Nat) (W cbm aB L uB : Nat) (aw : Nat → Nat) (anc msb D : Nat)
  (rec : Nat → Nat → Nat) (cbd : Nat) (v : Nat → Nat)

/-- ★ **the measured unlookup**: the register on `pos` measured in the `X` basis into
`[cbm, cbm + W)`, then the phase command -/
noncomputable def unlookupCom : BaseCom dim :=
  Com.useq (relLoop0 pos cbm W) (unlPhaseCom W cbm aB L uB aw anc msb D rec cbd v)

/-- bit `j` of the entry at a label's address -/
def unlBit (j : Nat) (F : Nat → Bool) : Bool :=
  unlMask L v (splitAddr aw D msb (hotLab aB L uB F)) (uAddr aB F L) j

/-- a wire the address does not read -/
def AddrOff (w : Nat) : Prop :=
  (w < aB ∨ aB + L ≤ w) ∧ (w < uB ∨ uB + 2 ^ L ≤ w) ∧ (∀ i, i < D → w ≠ aw i) ∧ w ≠ msb

/-- a wire the phase command keeps clear -/
def CleanOff (w : Nat) : Prop :=
  (w < uB ∨ uB + 2 ^ L ≤ w) ∧ (∀ j, j < D → w ≠ anc + j) ∧ w ∉ sweepRecs D rec ∧
    w ∉ deinitRecs L cbd L

/-- The measured register and its records. -/
structure UnlPos : Prop where
  hpos : ∀ i, i < W → pos i < cbm
  hinj : ∀ i, i < W → ∀ j, j < W → pos i = pos j → i = j
  hcbd : cbm + W ≤ dim
  pos_addr : ∀ i, i < W → AddrOff aB L uB aw msb D (pos i)
  pos_clean : ∀ i, i < W → CleanOff L uB anc D rec cbd (pos i)
  rec_addr : ∀ j, j < W → AddrOff aB L uB aw msb D (cbm + j)
  rec_clean : ∀ j, j < W → CleanOff L uB anc D rec cbd (cbm + j)

variable {pos W cbm aB L uB aw anc msb D rec cbd v}

theorem hotLab_upd {w : Nat} (h : AddrOff aB L uB aw msb D w) (F : Nat → Bool) (b : Bool) :
    hotLab aB L uB (update F w b) = update (hotLab aB L uB F) w b := by
  have hA : uAddr aB (update F w b) L = uAddr aB F L :=
    addrOf_congr _ L (fun i hi ↦ update_neq _ _ _ _ (by have := h.1; omega))
  have hV : oneLab uB (2 ^ L) (update F w b) (uVal aB (update F w b) L 0) =
      oneLab uB (2 ^ L) (update F w b) (uVal aB F L 0) :=
    oneLab_congr (fun q hq ↦ by rw [uVal_zero aB hq, uVal_zero aB hq, hA])
  unfold hotLab
  rw [hV, oneLab_upd_off h.2.1]

theorem unlAddr_upd {w : Nat} (h : AddrOff aB L uB aw msb D w) (F : Nat → Bool) (b : Bool) :
    splitAddr aw D msb (hotLab aB L uB (update F w b)) = splitAddr aw D msb (hotLab aB L uB F) ∧
      uAddr aB (update F w b) L = uAddr aB F L := by
  refine ⟨?_, addrOf_congr _ L (fun i hi ↦ update_neq _ _ _ _ (by have := h.1; omega))⟩
  rw [hotLab_upd h]
  unfold splitAddr
  rw [update_neq _ _ _ _ (Ne.symm h.2.2.2),
    addrOf_congr aw D (fun i hi ↦ update_neq _ _ _ _ (Ne.symm (h.2.2.1 i hi)))]

theorem unlBit_upd {w : Nat} (h : AddrOff aB L uB aw msb D w) (j : Nat) (F : Nat → Bool)
    (b : Bool) : unlBit aB L uB aw msb D v j (update F w b) = unlBit aB L uB aw msb D v j F := by
  unfold unlBit
  rw [(unlAddr_upd h F b).1, (unlAddr_upd h F b).2]

/-- the entry bit reads only the address: the low register, `aw` and `msb` -/
theorem unlBit_congr {F F' : Nat → Bool} (ha : ∀ i, i < L → F (aB + i) = F' (aB + i))
    (hw : ∀ i, i < D → F (aw i) = F' (aw i)) (hm : F msb = F' msb)
    (hwu : ∀ i, i < D → aw i < uB ∨ uB + 2 ^ L ≤ aw i) (hmu : msb < uB ∨ uB + 2 ^ L ≤ msb)
    (j : Nat) : unlBit aB L uB aw msb D v j F = unlBit aB L uB aw msb D v j F' := by
  have hA : uAddr aB F L = uAddr aB F' L := addrOf_congr _ L ha
  have h1 : addrOf aw (oneLab uB (2 ^ L) F (uVal aB F L 0)) D =
      addrOf aw (oneLab uB (2 ^ L) F' (uVal aB F' L 0)) D :=
    addrOf_congr aw D (fun i hi ↦ by rw [oneLab_off (hwu i hi), oneLab_off (hwu i hi)]; exact hw i hi)
  unfold unlBit splitAddr hotLab
  rw [hA, h1, oneLab_off hmu, oneLab_off hmu, hm]

theorem unlOmega_eq (Gm : UnlGeom (dim := dim) W cbm aB L uB aw anc msb D rec cbd)
    (F : Nat → Bool) :
    unlOmega W cbm aB L uB aw msb D v F =
      (-1 : ℂ) ^ recCount (unlMask L v) W cbm (splitAddr aw D msb (hotLab aB L uB F))
        (uAddr aB F L) F := by
  unfold unlOmega phasePhi
  rw [phaseCount_onehot (addrOf_lt _ F L) F (uVal aB F L 0) (fun j hj ↦ uVal_zero aB hj)
    Gm.recm_u]

theorem uClean_upd {w : Nat} (h : CleanOff L uB anc D rec cbd w) {F : Nat → Bool}
    (hF : UClean L uB anc D rec cbd F) (b : Bool) : UClean L uB anc D rec cbd (update F w b) :=
  ⟨fun q hq ↦ by rw [update_neq _ _ _ _ (by have := h.1; omega)]; exact hF.1 q hq,
    fun j hj ↦ by rw [update_neq _ _ _ _ (Ne.symm (h.2.1 j hj))]; exact hF.2.1 j hj,
    fun u hu ↦ by rw [update_neq _ _ _ _ (fun (e : u = w) ↦ h.2.2.1 (e ▸ hu))]; exact hF.2.2.1 u hu,
    fun u hu ↦ by rw [update_neq _ _ _ _ (fun (e : u = w) ↦ h.2.2.2 (e ▸ hu))]; exact hF.2.2.2 u hu⟩

theorem uClean_phAct (Pg : UnlPos (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd)
    {F : Nat → Bool} (hF : UClean L uB anc D rec cbd F) : UClean L uB anc D rec cbd (phAct pos W F) := by
  have hoff : ∀ w, (∀ i, i < W → w ≠ pos i) → phAct pos W F w = F w := fun w hw ↦
    phAct_off pos W F w hw
  refine ⟨fun q hq ↦ ?_, fun j hj ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hoff _ (fun i hi e ↦ by have := (Pg.pos_clean i hi).1; omega)]; exact hF.1 q hq
  · rw [hoff _ (fun i hi e ↦ (Pg.pos_clean i hi).2.1 j hj e.symm)]; exact hF.2.1 j hj
  · rw [hoff _ (fun i hi (e : u = pos i) ↦ (Pg.pos_clean i hi).2.2.1 (e ▸ hu))]
    exact hF.2.2.1 u hu
  · rw [hoff _ (fun i hi (e : u = pos i) ↦ (Pg.pos_clean i hi).2.2.2 (e ▸ hu))]
    exact hF.2.2.2 u hu

/-- ★★★ **the measured unlookup on a pair of labels**: when the measured register holds the entry
at each label's address, it is cleared coherently, and every record of the unlookup is a uniform
mixture -/
theorem unlookup_pair (Gm : UnlGeom (dim := dim) W cbm aB L uB aw anc msb D rec cbd)
    (Pg : UnlPos (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd) (f g : Nat → Bool)
    (hfC : UClean L uB anc D rec cbd f) (hgC : UClean L uB anc D rec cbd g)
    (hfv : ∀ i, i < W → f (pos i) = unlBit aB L uB aw msb D v i f)
    (hgv : ∀ i, i < W → g (pos i) = unlBit aB L uB aw msb D v i g)
    (hfr : ∀ i, i < W → f (cbm + i) = false) (hgr : ∀ i, i < W → g (cbm + i) = false) :
    c_eval (unlookupCom (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd v) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ W • mix dim (recs cbm W)
        ((1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (sweepRecs D rec)
          ((1 / 2 : ℂ) ^ (deinitRecs L cbd L).length • mix dim (deinitRecs L cbd L)
            (outerOf dim (phAct pos W f) (phAct pos W g)))) := by
  let Lm : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := fun ρ ↦ (1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (sweepRecs D rec)
        ((1 / 2 : ℂ) ^ (deinitRecs L cbd L).length • mix dim (deinitRecs L cbd L) ρ)
      map_add' := fun A B ↦ by simp only [mix_add, smul_add]
      map_smul' := fun c A ↦ by
        simp only [mix_smul, RingHom.id_apply, smul_smul]
        congr 1
        ring }
  have hLm : ∀ w ∈ recs cbm W, ∀ ρ, Lm (xConj dim w ρ) = xConj dim w (Lm ρ) := fun w _ ρ ↦ by
    show (1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (sweepRecs D rec)
        ((1 / 2 : ℂ) ^ (deinitRecs L cbd L).length • mix dim (deinitRecs L cbd L) (xConj dim w ρ)) =
      xConj dim w ((1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (sweepRecs D rec)
        ((1 / 2 : ℂ) ^ (deinitRecs L cbd L).length • mix dim (deinitRecs L cbd L) ρ))
    rw [mix_xConj, ← xConj_smul, mix_xConj, ← xConj_smul]
  exact relLoopParL_pair (unlPhaseCom W cbm aB L uB aw anc msb D rec cbd v)
    (unlOmega W cbm aB L uB aw msb D v) Lm (UClean L uB anc D rec cbd)
    (fun j a ↦ unlBit aB L uB aw msb D v j a) pos cbm W Pg.hcbd hLm Pg.hpos Pg.hinj
    (fun j hj a ha ↦ uClean_upd (Pg.rec_clean j hj) ha _)
    (fun a b hab ha hb ↦ unlPhase_pair v Gm a b hab ha hb)
    (fun j hj a ↦ by
      rw [unlOmega_eq Gm, unlOmega_eq Gm, (unlAddr_upd (Pg.rec_addr j hj) a _).1,
        (unlAddr_upd (Pg.rec_addr j hj) a _).2, recCount_flip hj]
      rfl)
    (fun a ha ↦ by
      rw [unlOmega_eq Gm]
      unfold recCount
      rw [Finset.sum_eq_zero (fun i hi ↦ by rw [ha i (Finset.mem_range.mp hi)]; simp [ind]),
        pow_zero])
    (fun i _ j hj a b ↦ unlBit_upd (Pg.pos_addr j hj) i a b)
    (fun i _ j hj a b ↦ unlBit_upd (Pg.rec_addr j hj) i a b) f g (uClean_phAct Pg hfC)
    (uClean_phAct Pg hgC) hfv hgv hfr hgr

/-- ★ the unlookup does not see an `X` on a wire it never touches -/
theorem unlookup_xcov (Gm : UnlGeom (dim := dim) W cbm aB L uB aw anc msb D rec cbd) {w : Nat}
    (hw : w < dim)
    (hwa : AddrOff aB L uB aw msb D w) (hwc : CleanOff L uB anc D rec cbd w)
    (hwd : w < cbd ∨ cbd + 2 ^ L ≤ w) (hwp : ∀ i, i < W → w ≠ pos i ∧ w ≠ cbm + i) :
    XCov dim w (unlookupCom (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd v) := by
  have ⟨ha, hu, hr, hau, har, hur⟩ := Gm.ug
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  obtain ⟨hwaa, hwau, hwaw, hwam⟩ := hwa
  have hTw : ¬ phaseTgt W cbm uB (2 ^ L) w := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (hwp (w - cbm) (by omega)).2 (by omega)
    · omega
  -- the measurement loop
  have hM : XCov dim w (relLoop0 pos cbm W : BaseCom dim) := by
    unfold relLoop0
    rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
    exact XCov_comAsc _ W (fun i hi ↦ relCell0_xcov (hwp i hi).1 (hwp i hi).2)
  -- the encoding
  have hI : XCov dim w (unaryInitCom (dim := dim) aB uB L) := by
    refine XCov_useq dim w _ _ (XCov_X dim w uB (by omega))
      (XCov_comAsc _ L (fun j hj ↦ XCov_comAsc _ _ (fun p hp ↦ ?_)))
    have hpL : p + 2 ^ j < 2 ^ L := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show j + 1 ≤ L by omega)
      rw [pow_succ] at this; omega
    exact XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega))
  -- the sweep, through the split lookup it equals
  have hS : XCov dim w (flatCom aw anc msb D (phaseLeaf (dim := dim) (unlMask L v) W cbm uB (2 ^ L))
      rec) := by
    have hsplit : XCov dim w (splitCom aw anc (phaseLeaf (dim := dim) (unlMask L v) W cbm uB (2 ^ L))
        (flatRecOf D rec) D msb 0) := by
      have hleafX : ∀ c b u, c < dim → ¬ phaseTgt W cbm uB (2 ^ L) c → u < dim →
          ¬ phaseTgt W cbm uB (2 ^ L) u → u ≠ c →
          XCov dim u (phaseLeaf (dim := dim) (unlMask L v) W cbm uB (2 ^ L) c b) :=
        fun c b u hc hct hu' hut huc ↦ phaseLeaf_xcov hc hct hu hu' hut huc
      have hi : ∀ i, i < D → w ≠ aw i ∧ w ≠ anc + i := fun i hi ↦ ⟨hwaw i hi, hwc.2.1 i hi⟩
      exact XCov_useq dim w _ _
        (qrom_xcov aw anc _ (flatRecOf D rec) _ hleafX D msb (2 ^ D) 0 w Gm.q1 hw hTw hwam
          (fun h ↦ hwc.2.2.1 (List.mem_append_left _ h)) hi)
        (XCov_useq dim w _ _ (XCov_X dim w msb hwam) (XCov_useq dim w _ _
          (qrom_xcov aw anc _ (flatRecOf D rec) _ hleafX D msb 0 (0 + 2 ^ D - 1) w Gm.q2 hw hTw hwam
            (fun h ↦ hwc.2.2.1 (List.mem_append_right _ h)) hi) (XCov_X dim w msb hwam)))
    intro ρ
    rw [flat_eq_split aw anc msb D _ rec 0, flat_eq_split aw anc msb D _ rec 0]
    exact hsplit ρ
  exact XCov_useq dim w _ _ hM (XCov_useq dim w _ _ hI (XCov_useq dim w _ _ hS
    (unaryDeinit_xcov Gm.ug hw hwaa hwau hwd)))

/-- the unlookup's records: the measurement's, the sweep's, the release's -/
abbrev unlRecs (W' cbm' L' D' : Nat) (rec' : Nat → Nat → Nat) (cbd' : Nat) : List Nat :=
  recs cbm' W' ++ (sweepRecs D' rec' ++ deinitRecs L' cbd' L')

/-- ★ the measured unlookup as a measuring relabelling: the register cleared -/
theorem unlookup_mix (Gm : UnlGeom (dim := dim) W cbm aB L uB aw anc msb D rec cbd)
    (Pg : UnlPos (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd) :
    FormalRV.QParamSpec.Hoare.MixAct (unlookupCom (dim := dim) pos W cbm aB L uB aw anc msb D rec cbd v)
      (fun F ↦ UClean L uB anc D rec cbd F ∧ (∀ i, i < W → F (pos i) = unlBit aB L uB aw msb D v i F) ∧
        ∀ i, i < W → F (cbm + i) = false)
      (unlRecs W cbm L D rec cbd) (phAct pos W) := by
  intro F G hF hG
  rw [unlookup_pair Gm Pg F G hF.1 hG.1 hF.2.1 hG.2.1 hF.2.2 hG.2.2]
  simp only [mix_smul, smul_smul]
  rw [← mix_append, ← mix_append]
  have hl1 : (sweepRecs D rec).length = 2 ^ D - 1 + (2 ^ D - 1) := by
    simp only [sweepRecs, splitRecs, List.length_append, recsOf_length]
  congr 1
  · rw [unlRecs, List.length_append, List.length_append, hl1, ← pow_add, ← pow_add]
    simp [recs]
  · rw [unlRecs, List.append_assoc]

end Unlookup

#verify_clean unlPhase_pair
#verify_clean unlookup_pair
#verify_clean unlookup_xcov
#verify_clean unlookup_mix

end FormalRV.Audit.Shared.UnaryQROM
