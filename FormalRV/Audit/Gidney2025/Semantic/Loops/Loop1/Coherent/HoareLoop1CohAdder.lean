import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohTools
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryRow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1AdderContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent

/-!
# Measured adder of a `gLoop1` window, from its placed row

This module reads the measured adder of a `gLoop1` window from the adder's placed row alone. The row at
one placement, polarized over its amplitude table (`BlockAt.pair_of_linear_kets`), moves every pair of
members to the pair of added members once the record band is forgotten (`word_pair`). A clean machine
word is the member at its own spectator and lane words (`member_self`), so on labels whose carry rail and
record band are clean (`AdderAdm`) the row moves the pair to the pair of `addAct` labels
(`adder_label_pair`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open GEWordContract (word ampCtx forgetRest_perm outer_label_word)
open ResourceProof (gDefs)
open HoareAddNoCarryRow (Vals addB row_fieldsP fam inWP outWP fam_toVecP fam_mem writer_memP
  recsD_nodup enc enc_inj triples triple_sum inWordP inLP inWordP_bits added_wordP laneBit)
open HoareAddNoCarryChain (CleanP wkP wk_propsP recsD mem_recsD)
open HoareAddNoCarryLabels (addAct)

/-! ### A clean word is a member -/

/-- the word a label holds on lane `r` of the placed adder -/
def laneWord (off n r x : Nat) : Nat := bitWord (fun i ↦ x.testBit (off + 3 * i + r)) n

/-- a clean word is the member at its own spectator and lane words -/
theorem member_self (dim J cb off x : Nat) (hx : x < 2 ^ dim) (hc : CleanP J cb off x) :
    inWordP dim off (J + 2) cb x (laneWord off (J + 2) 0 x) (laneWord off (J + 2) 1 x) = x := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < dim
  · rw [inWordP_bits _ _ _ _ _ _ _ _ hq]
    unfold inLP
    by_cases h1 : q < off
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : q < off + 3 * (J + 2)
      · rw [if_pos h2]
        unfold laneBit laneWord
        have hi : (q - off) / 3 < J + 2 := by omega
        by_cases h0 : (q - off) % 3 = 0
        · rw [if_pos h0, testBit_bitWord _ _ _ hi,
            show off + 3 * ((q - off) / 3) + 0 = q by omega]
        · by_cases h1' : (q - off) % 3 = 1
          · rw [if_neg h0, if_pos h1', testBit_bitWord _ _ _ hi,
              show off + 3 * ((q - off) / 3) + 1 = q by omega]
          · rw [if_neg h0, if_neg h1']
            have e := hc.1 ((q - off) / 3) (by omega)
            rw [show off + 3 * ((q - off) / 3) + 2 = q by omega] at e
            exact e.symm
      · rw [if_neg h2]
        by_cases h3 : cb ≤ q ∧ q < cb + (J + 2 - 1)
        · rw [if_pos h3]
          have e := hc.2 (q - cb) (by omega)
          rw [show cb + (q - cb) = q by omega] at e
          exact e.symm
        · rw [if_neg h3]
  · have hp : 2 ^ dim ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le
        (show inWordP dim off (J + 2) cb x _ _ < 2 ^ dim from bitWord_lt _ dim) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hp)]

/-! ### The placed row on pairs of members -/

/-- a placed family column, linear in the amplitude table; lane `base+1` holds `g a b` -/
noncomputable def famLin (dim off n cb : Nat) (g : Nat → Nat → Nat) :
    (Nat → ℂ) →ₗ[ℂ] GEWordContract.Vec dim where
  toFun α := ∑ z ∈ Finset.range (2 ^ dim), ∑ a ∈ Finset.range (2 ^ n),
    ∑ b ∈ Finset.range (2 ^ n), α (enc dim n z a b) • word dim (inWordP dim off n cb z a (g a b))
  map_add' α β := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r α := by
    simp only [Pi.smul_apply, smul_eq_mul, SemigroupAction.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem famLin_single (dim off n cb : Nat) (g : Nat → Nat → Nat) (z a b : Nat)
    (hz : z < 2 ^ dim) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    famLin dim off n cb g (fun i ↦ if i = enc dim n z a b then 1 else 0) =
      word dim (inWordP dim off n cb z a (g a b)) := by
  show ∑ z' ∈ Finset.range (2 ^ dim), ∑ a' ∈ Finset.range (2 ^ n),
    ∑ b' ∈ Finset.range (2 ^ n), (if enc dim n z' a' b' = enc dim n z a b then (1 : ℂ) else 0) •
      word dim (inWordP dim off n cb z' a' (g a' b')) = _
  rw [triple_sum (fun z' a' b' ↦ (if enc dim n z' a' b' = enc dim n z a b then (1 : ℂ) else 0) •
    word dim (inWordP dim off n cb z' a' (g a' b')))]
  have hmem : (z, a, b) ∈ triples dim n := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hz, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩
  rw [Finset.sum_eq_single_of_mem (z, a, b) hmem (fun p hp hne ↦ ?_)]
  · simp only [if_pos trivial, one_smul]
  · have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hp2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
    have hne' : enc dim n p.1 p.2.1 p.2.2 ≠ enc dim n z a b := by
      intro e
      obtain ⟨e1, e2, e3⟩ := enc_inj hp1 hz hp2 ha e
      exact hne (Prod.ext e1 (Prod.ext e2 e3))
    simp only [if_neg hne', zero_smul]

/-- the record band as a filter of the register -/
def recF (dim cb k : Nat) : List Nat :=
  (List.range dim).filter (fun w ↦ decide (cb ≤ w ∧ w < cb + k))

theorem recF_perm (dim cb k : Nat) (hd : cb + k ≤ dim) : (recF dim cb k).Perm (recsD cb k) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range).filter _) (recsD_nodup cb _)
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    mem_recsD]
  constructor
  · intro hw; omega
  · intro hw; omega

/-- The placed row at one placement moves every pair of members to the pair of added
members once the record band is forgotten. -/
theorem word_pair (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (C : Nat → BaseCom dim) (hrow : PlacedRow HoareAddNoCarry.row gDefs F c dim C)
    (hoff : off < dim) (hn : 2 ≤ n) (hcb : off + 3 * n ≤ cb) (hd : cb + (n - 1) ≤ dim)
    (z a b z' a' b' : Nat) (hz : z < 2 ^ dim) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hz' : z' < 2 ^ dim) (ha' : a' < 2 ^ n) (hb' : b' < 2 ^ n) :
    forgetRest dim (recsD cb (n - 1))
        (c_eval (C off) (word dim (inWordP dim off n cb z a b) *
          (word dim (inWordP dim off n cb z' a' b'))ᴴ)) =
      forgetRest dim (recsD cb (n - 1))
        (word dim (inWordP dim off n cb z a ((a + b) % 2 ^ n)) *
          (word dim (inWordP dim off n cb z' a' ((a' + b') % 2 ^ n)))ᴴ) := by
  have hblk := block_of_placedRow HoareAddNoCarry.row gDefs F c dim [("α", none)] rfl C hrow
    off hoff
  set c' := c.withVar "base" (off : ℂ) with hc'
  have hv : Vals c' dim n cb := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc', lookupVar_withVar_ne' _ _ _ _ (by decide)]
    · exact h.hdim
    · exact h.hn
    · exact h.hcb
  have hb0 : c'.lookupVar "base" = (off : ℂ) := lookupVar_withVar_shadows _ _ _
  have hva (α : Nat → ℂ) : Vals (ampCtx c' α) dim n cb := ⟨hv.hdim, hv.hn, hv.hcb⟩
  have hba (α : Nat → ℂ) : (ampCtx c' α).lookupVar "base" = (off : ℂ) := hb0
  have hlook (α : Nat → ℂ) : (ampCtx c' α).lookupAmp "α" = α :=
    funext (GEWordContract.ampCtx_amp c' α)
  have hreq (α : Nat → ℂ) : SProp'.holds gDefs F (ampCtx c' α) HoareAddNoCarry.row.requires :=
    ⟨holds_le _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hva α).hn) hn,
      holds_le _ _ _ _ _ (off + 3 * n) cb (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hba α))
        (valN_mul _ _ _ _ _ 3 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hva α).hn)))
        (valN_var _ _ _ _ _ (hva α).hcb) hcb,
      holds_le _ _ _ _ _ (cb + (n - 1)) dim (valN_add _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (hva α).hcb)
        (valN_sub _ _ _ _ _ n 1 (valN_var _ _ _ _ _ (hva α).hn) (valN_lit _ _ _ _) (by omega)))
        (valN_var _ _ _ _ _ (hva α).hdim) hd⟩
  unfold Block at hblk
  have hrowα : ∀ α, BlockAt addB gDefs F (ampCtx c' α) dim (C off) := fun α ↦ hblk α (hreq α)
  have hin : ∀ α, Ket.toVec gDefs F (ampCtx c' α) dim (fam inWP) =
      famLin dim off n cb (fun _ b ↦ b) α := by
    intro α
    have e := fam_toVecP F dim n cb off (ampCtx c' α) (hva α) (hba α) (by omega) hcb hd false
    simp only [Bool.false_eq_true, if_false, hlook] at e
    rw [e]
    rfl
  have hout : ∀ α, Ket.toVec gDefs F (ampCtx c' α) dim (fam outWP) =
      famLin dim off n cb (fun a b ↦ (a + b) % 2 ^ n) α := by
    intro α
    have e := fam_toVecP F dim n cb off (ampCtx c' α) (hva α) (hba α) (by omega) hcb hd true
    simp only [if_true, hlook] at e
    rw [e]
    rfl
  have hrest : ∀ α, restWires dim (Ket.wires gDefs F (ampCtx c' α) (fam outWP)) =
      recF dim cb (n - 1) := by
    intro α
    unfold restWires recF
    apply List.filter_congr
    intro w hw
    have hwd := List.mem_range.mp hw
    have hm := fam_mem F dim n cb (ampCtx c' α) (hva α) outWP _ (fun z a b q ↦
      (writer_memP F dim n cb off z a b (ampCtx c' α) (hva α) (hba α) (by omega) hcb hd q).2) w
    refine decide_eq_decide.mpr ⟨fun hno ↦ ?_, fun hr hw' ↦ (hm.mp hw').2 hr⟩
    by_contra hr
    exact hno (hm.mpr ⟨hwd, hr⟩)
  have hA : addB.assumes = some { ket := fam inWP } := row_fieldsP.2.1
  have hE : addB.ensures = some { ket := fam outWP } := row_fieldsP.2.2
  have hp := BlockAt.pair_of_linear_kets addB gDefs F dim (ampCtx c') (C off)
    { ket := fam inWP } { ket := fam outWP } (recF dim cb (n - 1)) hA hE rfl rfl
    (famLin dim off n cb (fun _ b ↦ b)) (famLin dim off n cb (fun a b ↦ (a + b) % 2 ^ n))
    hin hout hrest hrowα (fun i ↦ if i = enc dim n z a b then 1 else 0)
    (fun i ↦ if i = enc dim n z' a' b' then 1 else 0)
  rw [famLin_single _ _ _ _ _ z a b hz ha hb, famLin_single _ _ _ _ _ z' a' b' hz' ha' hb',
    famLin_single _ _ _ _ _ z a b hz ha hb, famLin_single _ _ _ _ _ z' a' b' hz' ha' hb'] at hp
  rw [← forgetRest_perm dim (recF_perm dim cb (n - 1) hd),
    ← forgetRest_perm dim (recF_perm dim cb (n - 1) hd)]
  exact hp

#verify_clean member_self
#verify_clean word_pair

/-! ### The placed row on pairs of clean labels -/

/-- a label the placed adder admits: clean carry rail and record band -/
def AdderAdm (J cb off : Nat) (f : Nat → Bool) : Prop :=
  (∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) ∧ ∀ k, k ≤ J → f (cb + k) = false

theorem bits_bitWord (dim : Nat) (f : Nat → Bool) : Nat.testBit (bitWord f dim) = trunc dim f := by
  funext q
  unfold trunc
  split_ifs with hq
  · exact testBit_bitWord f dim q hq
  · exact testBit_bitWord_high f dim q (by omega)

theorem bitWord_bits (dim y : Nat) (hy : y < 2 ^ dim) : bitWord (Nat.testBit y) dim = y :=
  (bitWord_eq_iff _ _ _ hy).mpr (fun _ _ ↦ rfl)

/-- the adder's row on a pair of admitted labels: the pair of `addAct` labels, once the
record band is forgotten -/
theorem adder_label_pair (F dim J cb off : Nat) (c : Ctx) (h : Vals c dim (J + 2) cb)
    (C : Nat → BaseCom dim) (hrow : PlacedRow HoareAddNoCarry.row gDefs F c dim C)
    (hoff : off < dim) (hcb : off + 3 * (J + 2) ≤ cb) (hd : cb + (J + 1) ≤ dim)
    (f g : Nat → Bool) (hf : AdderAdm J cb off f) (hg : AdderAdm J cb off g) :
    forgetRest dim (recsD cb (J + 1)) (c_eval (C off) (outerOf dim f g)) =
      forgetRest dim (recsD cb (J + 1))
        (outerOf dim (addAct off J (trunc dim f)) (addAct off J (trunc dim g))) := by
  have hclean (u : Nat → Bool) (hu : AdderAdm J cb off u) : CleanP J cb off (bitWord u dim) :=
    ⟨fun j hj ↦ by rw [testBit_bitWord _ _ _ (by omega)]; exact hu.1 j hj,
      fun k hk ↦ by rw [testBit_bitWord _ _ _ (by omega)]; exact hu.2 k hk⟩
  have hadd (u : Nat → Bool) (hu : AdderAdm J cb off u) :
      inWordP dim off (J + 2) cb (bitWord u dim) (laneWord off (J + 2) 0 (bitWord u dim))
          (((laneWord off (J + 2) 0 (bitWord u dim)) +
            (laneWord off (J + 2) 1 (bitWord u dim))) % 2 ^ (J + 2)) =
        wkP J cb off (J + 1) (bitWord u dim) := by
    rw [← added_wordP dim J cb off _ _ _ hcb hd,
      member_self dim J cb off _ (bitWord_lt u dim) (hclean u hu)]
  have hlab (u : Nat → Bool) (hu : AdderAdm J cb off u) :
      word dim (wkP J cb off (J + 1) (bitWord u dim)) =
        f_to_vec dim (addAct off J (trunc dim u)) := by
    obtain ⟨hbits, _, hlt⟩ := wk_propsP dim J cb off hcb hd _ (bitWord_lt u dim)
      (hclean u hu) (J + 1) le_rfl
    have e : Nat.testBit (wkP J cb off (J + 1) (bitWord u dim)) = addAct off J (trunc dim u) := by
      rw [hbits, bits_bitWord]
      rfl
    rw [← e]
    conv_lhs => rw [← bitWord_bits dim _ hlt]
    exact (FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ (testBit_bitWord _ dim q hq).symm)).symm
  rw [outer_label_word dim f g]
  have hp := word_pair F dim (J + 2) cb off c h C hrow hoff (by omega) hcb (by omega)
    (bitWord f dim) (laneWord off (J + 2) 0 (bitWord f dim))
    (laneWord off (J + 2) 1 (bitWord f dim))
    (bitWord g dim) (laneWord off (J + 2) 0 (bitWord g dim))
    (laneWord off (J + 2) 1 (bitWord g dim)) (bitWord_lt f dim) (bitWord_lt _ _)
    (bitWord_lt _ _) (bitWord_lt g dim) (bitWord_lt _ _) (bitWord_lt _ _)
  rw [member_self dim J cb off _ (bitWord_lt f dim) (hclean f hf),
    member_self dim J cb off _ (bitWord_lt g dim) (hclean g hg), hadd f hf, hadd g hg,
    show J + 2 - 1 = J + 1 by omega] at hp
  rw [hp, hlab f hf, hlab g hg]
  rfl

#verify_clean adder_label_pair

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
