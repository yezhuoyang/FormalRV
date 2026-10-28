import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictSuffix

/-!
# Strict reverse step on the input family: records, statement-14 cells, regrouping

This module runs the strict reverse step of the third loop on its input family. It shows that the measured
adder's action reads only the helper rails (`addAct_congr`), forgets the lookup and subtraction records
(`lsLabel`, `lookup_sub_marginal`), proves the label-level statement-14 and statement-15 cell facts
(`s14LabelL_facts`, `s15LabelL_congr`), regroups the vented sum by readings (`vented_regroup`), and states
the strict comparison phase on a flag-corrected side (`strict_on_side`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ReadoutGraphSupport (evalLin marginal_stage)
open scoped BigOperators ComplexOrder

/-- The measured adder's action reads only the helper rails and keeps every other wire. -/
theorem addAct_congr (off J : Nat) (f f' : Nat → Bool)
    (hc : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false)
    (hc' : ∀ j, j ≤ J + 1 → f' (off + 3 * j + 2) = false)
    (hr : ∀ j, j ≤ J + 1 → f (off + 3 * j) = f' (off + 3 * j) ∧
      f (off + 3 * j + 1) = f' (off + 3 * j + 1))
    (w : Nat) (hw : (∀ j, j ≤ J + 1 →
      w ≠ off + 3 * j ∧ w ≠ off + 3 * j + 1 ∧ w ≠ off + 3 * j + 2) → f w = f' w) :
    addAct off J f w = addAct off J f' w := by
  by_cases hin : ∃ j, j ≤ J + 1 ∧
      (w = off + 3 * j ∨ w = off + 3 * j + 1 ∨ w = off + 3 * j + 2)
  · obtain ⟨j, hj, h0 | h1 | h2⟩ := hin
    · subst h0
      rw [final_read off J f hc j hj, final_read off J f' hc' j hj, (hr j hj).1]
    · subst h1
      let a := bitWord (fun t ↦ f (off + 3 * t)) (J + 2)
      let b := bitWord (fun t ↦ f (off + 3 * t + 1)) (J + 2)
      have ha : ∀ t, t ≤ J + 1 → f (off + 3 * t) = a.testBit t :=
        fun t ht ↦ (testBit_bitWord (fun t ↦ f (off + 3 * t)) (J + 2) t (by omega)).symm
      have hb : ∀ t, t ≤ J + 1 → f (off + 3 * t + 1) = b.testBit t :=
        fun t ht ↦ (testBit_bitWord (fun t ↦ f (off + 3 * t + 1)) (J + 2) t (by omega)).symm
      rw [final_target_sum off J f hc a b ha hb j hj,
        final_target_sum off J f' hc' a b (fun t ht ↦ (hr t ht).1.symm.trans (ha t ht))
          (fun t ht ↦ (hr t ht).2.symm.trans (hb t ht)) j hj]
    · subst h2
      rw [final_carry off J f hc j hj, final_carry off J f' hc' j hj]
  · push Not at hin
    rw [final_rest off J f hc w hin, final_rest off J f' hc' w hin]
    exact hw hin

/-- The first lookup's records. -/
def lkRecs (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (v "cb") (lkRecords v)

/-- The subtraction's records. -/
def subRecs (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (release v) (v "ell")

/-- The first lookup's word after an initial rail-0 word. -/
noncomputable def outTable (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    (addr : Nat) : Nat :=
  xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff") addr
      (2 ^ (2 * v "w3")))

/-- The first lookup and the subtraction on one input label. -/
noncomputable def lsLabel (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  addAct (v "helpBase") (v "ell" - 1)
    (HoareLookupConsume.familyLabel false (lookupValues v (v "tOff") (v "cb"))
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookupValues v (v "tOff") (v "cb")) f))

/-- Statements 3-4 on the input family, through the parsed lookup and subtraction rows: the
retained marginal over both callees' records is the family of their output labels. -/
theorem lookup_sub_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    forgetRest (v "dim") (subRecs v ++ lkRecs v)
        (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
          (superOf (v "dim") S a lab)) =
      forgetRest (v "dim") (subRecs v ++ lkRecs v)
        (superOf (v "dim") S a (fun x ↦ lsLabel v aenv (lab x))) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let Lk := fun f ↦ HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfitS : release v + v "ell" ≤ v "dim" := by
    have hf := recSub_fit v h (release v + (v "ell" - 1), false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell" - 1, by omega, rfl⟩)
    simp only at hf
    omega
  have hfitM : release v + v "ell" + (v "ell" + 1) ≤ v "dim" := by
    have hf := recMx1_fit v h (release v + v "ell" + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    simp only at hf
    omega
  have hlk (q : Nat) (hq : q ∈ lkRecs v) : v "cb" ≤ q ∧ q < release v := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hsb (q : Nat) (hq : q ∈ subRecs v) : release v ≤ q ∧ q < release v + v "ell" := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by omega
  have he1 := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv)
    lv (HoareLookupWriters.argumentCtx_values c lv) (lookup_layout v h _ _ hcb hfit)
    (arrAt aenv "Tanf") ht S a lab hpp hrec (lkRecs v)
    (by
      intro q hlo hhi
      change v "cb" ≤ q at hlo
      change q < v "cb" + lkRecords v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr ⟨q - v "cb", by omega, by omega⟩)
    (lookupCmd v aenv (v "tOff") (v "cb")) lookupRow
  let sigma := c_eval (lookupCmd v aenv (v "tOff") (v "cb")) (superOf (v "dim") S a lab)
  have hpost (x : ι) (hx : x ∈ S) : mxSubInput v (outTable v aenv table) (Lk (lab x)) :=
    mx_lookup_post_input v h (arrAt aenv "Tanf") table (lab x) (hpp x hx) (hrec x hx) (hin x hx)
  have hsupp : ReadoutGraphSupport.Supported (mxSubInput v (outTable v aenv table)) sigma :=
    mx_input_of_lookup F c v h aenv ht S a lab (outTable v aenv table) hpp hrec hpost lookupRow
  have hlkdim : ∀ q ∈ lkRecs v, q < v "dim" := fun q hq ↦ by have := hlk q hq; omega
  have hsbdim : ∀ q ∈ subRecs v, q < v "dim" := fun q hq ↦ by have := hsb q hq; omega
  have notlk (q : Nat) (hq : q < v "cb" ∨ release v ≤ q) : q ∉ lkRecs v := fun hm ↦ by
    have := hlk q hm; omega
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase") (v "ell") (release v) :=
    ⟨by omega, by unfold release; omega, hfitS⟩
  have carry (f : Nat → Bool) (hf : mxSubInput v (outTable v aenv table) f) :
      ∀ j, j ≤ v "ell" - 1 + 1 → f (v "helpBase" + 3 * j + 2) = false := fun j hj ↦ by
    simpa only [Nat.add_assoc] using hf.1 j (by omega)
  have stage := marginal_stage (lkRecs v) (subRecs v) hlkdim hsbdim
    (mxSubInput v (outTable v aenv table))
    (fun f f' hoff hf ↦ by
      have e (q : Nat) (hq : q < v "dim") (hn : q < v "cb" ∨ release v ≤ q) : f' q = f q :=
        (hoff q hq (notlk q hn)).symm
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [e _ (by omega) (Or.inl (by omega))]; exact hf.1 k hk
      · rw [e _ (by omega) (Or.inr (by omega))]; exact hf.2.1 k hk
      · rw [e _ (by omega) (Or.inr (by omega))]; exact hf.2.2.1 k hk
      · have haddr : bitWord (fun t ↦ f' (v "addrBase" + t)) (2 * v "w3") =
            bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3") :=
          bitWord_congr _ _ _ (fun t ht ↦ e _ (by omega) (Or.inl (by omega)))
        rw [e _ (by omega) (Or.inl (by omega)), haddr]
        exact hf.2.2.2 k hk)
    (evalLin (subCmd v)) (fun _ _ ↦ (1 : ℂ)) (addAct (v "helpBase") (v "ell" - 1))
    (fun f hf w hw ↦ by
      have := hlk w hw
      exact final_rest _ _ f (carry f hf) w (fun j hj ↦ by omega))
    (fun f f' hf hf' hoff w hw hwr ↦ by
      apply addAct_congr _ _ f f' (carry f hf) (carry f' hf')
      · intro j hj
        exact ⟨hoff _ (by omega) (notlk _ (Or.inl (by omega))),
          hoff _ (by omega) (notlk _ (Or.inl (by omega)))⟩
      · intro _
        exact hoff w hw hwr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [one_smul]
      exact HoareModAddSubActionConsume.row_on_action_pair F c _ _ _ _ hv hs f g
        (fun j hj ↦ hf.1 j hj) (fun j hj ↦ hg.1 j hj)
        (fun j hj ↦ hf.2.1 j hj) (fun j hj ↦ hg.2.1 j hj) _
        (fun q hlo hhi ↦ List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
          ⟨q - release v, by omega, by omega⟩))
        (subCmd v) subRow)
    sigma hsupp (S ×ˢ S) (fun p ↦ a p.1 * star (a p.2)) (fun p ↦ Lk (lab p.1))
    (fun p ↦ Lk (lab p.2))
    (fun p hp _ ↦ ⟨hpost p.1 (Finset.mem_product.mp hp).1, hpost p.2 (Finset.mem_product.mp hp).2⟩)
    (by
      refine he1.trans ?_
      show forgetRest (v "dim") (lkRecs v) (superOf (v "dim") S a (fun x ↦ Lk (lab x))) = _
      congr 1
      unfold superOf
      rw [← Finset.sum_product'] <;> rfl)
  change forgetRest (v "dim") (subRecs v ++ lkRecs v) (evalLin (subCmd v) sigma) = _
  rw [stage]
  congr 1
  unfold superOf
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  simp only [mul_one]
  rfl

#verify_clean addAct_congr
#verify_clean lookup_sub_marginal

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- Forgetting a basis pair depends only on the labels off the forgotten wires, when each pair
agrees on them. -/
theorem forgetRest_outerOf_congr {dim : Nat} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (u v u' v' : Nat → Bool)
    (hu : ∀ w, w < dim → w ∉ K → u w = u' w) (hv : ∀ w, w < dim → w ∉ K → v w = v' w)
    (huv : ∀ w ∈ K, u w = v w) (huv' : ∀ w ∈ K, u' w = v' w) :
    forgetRest dim K (outerOf dim u v) = forgetRest dim K (outerOf dim u' v') := by
  rcases ReadoutGraphSupport.forgetRest_outerOf_cases dim K u v hK with
    ⟨⟨w, hw, hne⟩, _⟩ | ⟨_, a, b, he, hoff, hon⟩
  · exact absurd (huv w hw) hne
  rcases ReadoutGraphSupport.forgetRest_outerOf_cases dim K u' v' hK with
    ⟨⟨w, hw, hne⟩, _⟩ | ⟨_, a', b', he', hoff', hon'⟩
  · exact absurd (huv' w hw) hne
  rw [he, he']
  unfold outerOf
  have ha : ∀ q, q < dim → a q = a' q := by
    intro q hq
    by_cases hqK : q ∈ K
    · rw [(hon q hqK).1, (hon' q hqK).1]
    · rw [(hoff q hqK).1, (hoff' q hqK).1]
      exact hu q hq hqK
  have hb : ∀ q, q < dim → b q = b' q := by
    intro q hq
    by_cases hqK : q ∈ K
    · rw [(hon q hqK).2, (hon' q hqK).2]
    · rw [(hoff q hqK).2, (hoff' q hqK).2]
      exact hv q hq hqK
  rw [f_to_vec_congr dim a a' ha, f_to_vec_congr dim b b' hb]

/-- Forgetting a basis pair that disagrees on a forgotten wire gives zero. -/
theorem forgetRest_outerOf_zero {dim : Nat} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (u v : Nat → Bool) (w : Nat) (hw : w ∈ K) (hne : u w ≠ v w) :
    forgetRest dim K (outerOf dim u v) = 0 := by
  rcases ReadoutGraphSupport.forgetRest_outerOf_cases dim K u v hK with ⟨_, hz⟩ | ⟨hag, _⟩
  · exact hz
  · exact absurd (hag w hw) hne

/-- A readout branch reads only the label's own value off its data and record wires. -/
theorem branch_congr (base stride cb W m : Nat) (f f' : Nat → Bool) (hs : 0 < stride)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b) (q : Nat)
    (hq : (∀ k < W, q ≠ base + stride * k) → (∀ k < W, q ≠ cb + k) → f q = f' q) :
    HoareXReadoutInstrument.branch base stride cb W m f q =
      HoareXReadoutInstrument.branch base stride cb W m f' q := by
  by_cases hd : ∃ k < W, q = base + stride * k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ f hs hsep k hk,
      HoareXReadoutInstrument.branch_data _ _ _ _ _ f' hs hsep k hk]
  by_cases hr : ∃ k < W, q = cb + k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ f k hk,
      HoareXReadoutInstrument.branch_record _ _ _ _ _ f' k hk]
  have hd' : ∀ k < W, q ≠ base + stride * k := fun k hk he ↦ hd ⟨k, hk, he⟩
  have hr' : ∀ k < W, q ≠ cb + k := fun k hk he ↦ hr ⟨k, hk, he⟩
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f hd' hr',
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f' hd' hr']
  exact hq hd' hr'

/-- The lookup and subtraction record wires. -/
theorem mem_lsRecs (v : String → Nat) (w : Nat) (hw : w ∈ subRecs v ++ lkRecs v) :
    v "cb" ≤ w ∧ w < release v + v "ell" := by
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
    omega
  · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
    omega

/-- The add-back output reads only the label off the lookup and subtraction records. -/
theorem s14gL_congr (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f f' : Nat → Bool)
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w)
    (q : Nat) (hq : q < v "dim") (hqr : q < v "cb" ∨ release v + v "ell" ≤ q) :
    s14gL v r m f q = s14gL v r m f' q := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hb : bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) (v "ell" + 1) =
      bitWord (fun k ↦ f' (v "helpBase" + (3 * k + 1))) (v "ell" + 1) :=
    bitWord_congr _ _ _ (fun k hk ↦ hff _ (by omega) (Or.inl (by omega)))
  have hz : (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
      (v "ell" + 1) r.val f) (v "dim")).testBit q =
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
      (v "ell" + 1) r.val f') (v "dim")).testBit q := by
    rw [testBit_bitWord _ _ _ hq, testBit_bitWord _ _ _ hq]
    exact branch_congr _ _ _ _ _ f f' (by decide) (fun a b _ _ ↦ by omega) q
      (fun _ _ ↦ hff q hq hqr)
  unfold s14gL label HoareConstAddCoherent.labIn
  rw [hb, hz]

/-- The flag-corrected side reads only the label off the lookup and subtraction records. -/
theorem s14LabelL_congr (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f f' : Nat → Bool)
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w)
    (q : Nat) (hq : q < v "dim") (hqr : q < v "cb" ∨ release v + v "ell" ≤ q) :
    s14LabelL v r m f q = s14LabelL v r m f' q := by
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hslot : release v + v "ell" ≤ v "cb" + v "rOff" := by
    have := h.slot_above
    unfold bandWidth at this
    unfold release
    omega
  have hsd : v "cb" + v "rOff" < v "dim" := by
    have := h.slot_top; have := h.rec_dim; omega
  have hs := s14gL_congr v h r m f f' hff _ hsd (Or.inr hslot)
  unfold s14LabelL
  rw [update_apply, update_apply, hs]
  split_ifs
  · rfl
  · exact s14gL_congr v h r m f f' hff q hq hqr

/-- The flag-corrected side keeps the lookup and subtraction records. -/
theorem s14LabelL_rs (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (w : Nat)
    (hw : v "cb" ≤ w ∧ w < release v + v "ell") (hwd : w < v "dim") :
    s14LabelL v r m f w = f w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  unfold s14LabelL
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  simp only [s14gL, label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [if_neg]
  rw [testBit_bitWord _ _ _ hwd]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

/-- The flag-corrected side clears the add-back records. -/
theorem s14LabelL_recAB (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (k : Nat) (hk : k < v "ell") :
    s14LabelL v r m f (release v + 2 * v "ell" + 1 + k) = false := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  unfold s14LabelL
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  simp only [s14gL, label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

/-- The second lookup's output reads only its input off the lookup and subtraction records. -/
theorem out2_congr (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (u u' : Nat → Bool)
    (hu : Meets (postCells v) u) (hu' : Meets (postCells v) u')
    (huu : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → u w = u' w)
    (w : Nat) (hw : w < v "dim") (hwr : w < v "cb" ∨ release v + v "ell" ≤ w) :
    out2 v aenv u w = out2 v aenv u' w := by
  let lv := lookup2Values v
  let cb2 := release v + 3 * v "ell" + 3
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hfit2 : cb2 + lkRecords v ≤ v "dim" := by
    have hb := (geo v h).2.2.2.1
    dsimp only [cb2]
    unfold release lkRecords bandWidth at *
    omega
  have hcb2 : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := lookup_layout v h (v "tOff" + 2 ^ (2 * v "w3")) cb2 hcb2 hfit2
  by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), w = v "ppBase" + j :=
      ⟨w - v "ppBase", by omega, by omega⟩
    have e1 : out2 v aenv u (v "ppBase" + j) = false := HoareLookupWriters.label_pp lv _ _ _ j hj
    have e2 : out2 v aenv u' (v "ppBase" + j) = false := HoareLookupWriters.label_pp lv _ _ _ j hj
    rw [e1, e2]
  by_cases hr0 : ∃ k < v "ell" + 1, w = v "helpBase" + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hr0
    have e (x : Nat → Bool) : out2 v aenv x (v "helpBase" + 3 * k) =
        (xorNN (v "ell" + 1) (bitWord (fun j ↦ x (v "helpBase" + 3 * j)) (v "ell" + 1))
          (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
            (v "tOff" + 2 ^ (2 * v "w3")) (bitWord (fun t ↦ x (v "addrBase" + t)) (2 * v "w3"))
            (2 ^ (2 * v "w3")))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e u, e u', bitWord_congr _ _ _ (fun j (hj : j < v "ell" + 1) ↦
        huu _ (by omega) (Or.inl (by omega))),
      bitWord_congr _ _ _ (fun t (ht : t < 2 * v "w3") ↦ huu _ (by omega) (Or.inl (by omega)))]
  have hpos : ∀ j < v "ell" + 1, w ≠ v "helpBase" + 3 * j := fun j hj he ↦ hr0 ⟨j, hj, he⟩
  rw [out2_off v h aenv u hu w hw (by omega) hpos, out2_off v h aenv u' hu' w hw (by omega) hpos]
  exact huu w hw hwr

#verify_clean forgetRest_outerOf_congr
#verify_clean forgetRest_outerOf_zero
#verify_clean branch_congr
#verify_clean mem_lsRecs
#verify_clean s14gL_congr
#verify_clean s14LabelL_congr
#verify_clean s14LabelL_rs
#verify_clean s14LabelL_recAB
#verify_clean out2_congr

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareAddNoCarryLabels (addAct final_carry final_rest)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The readings of statements 5-14: the first readout's outcome and the add-back reading. -/
abbrev R14 (v : String → Nat) : Type := Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1)

/-- The readings through statement 15: a second-readout outcome on the selected reading, or
the unselected reading. -/
abbrev R15 (v : String → Nat) : Type := (Fin (2 ^ (v "ell" + 1)) × R14 v) ⊕ R14 v

/-- The first readout's vented reading factor and the add-back readout's phase of a label. -/
noncomputable def kL (v : String → Nat) (table : Nat → Nat) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) : ℂ :=
  ReadoutGraphFamily.sign (v "ell" + 1) r.val (table (ewWord (v "addrBase") (2 * v "w3") f)) *
    (-1 : ℂ) ^ (m.val * wrap (v "ell")
      (bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) (v "ell" + 1)))

/-- The vented statement-14 pair coefficient on two labels. -/
noncomputable def c14L (v : String → Nat) (table : Nat → Nat) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f g : Nat → Bool) : ℂ :=
  if s14gL v r m f (v "cb" + v "rOff") = s14gL v r m g (v "cb" + v "rOff") then
    (1 / 2 : ℂ) ^ (v "ell" + 1) * (1 / 2 : ℂ) * (star (kL v table r m g) * kL v table r m f)
  else 0

/-- The vented statement-15 pair coefficient on two labels. -/
noncomputable def c15L (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat) (q : R15 v)
    (f g : Nat → Bool) : ℂ :=
  let sel := fun u : Nat → Bool ↦ if u (fixup v + 1) = true then (1 : ℂ) else 0
  let uns := fun u : Nat → Bool ↦ if u (fixup v + 1) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
  Sum.elim
    (fun z : Fin (2 ^ (v "ell" + 1)) × R14 v ↦ c14L v table z.2.1 z.2.2 f g *
      (sel (s14LabelL v z.2.1 z.2.2 f) * star (sel (s14LabelL v z.2.1 z.2.2 g))) * 1 *
      (sp (out2 v aenv (s14LabelL v z.2.1 z.2.2 f)) *
        star (sp (out2 v aenv (s14LabelL v z.2.1 z.2.2 g)))) *
      (1 / 2 : ℂ) ^ (v "ell" + 1))
    (fun z : R14 v ↦ c14L v table z.1 z.2 f g *
      (uns (s14LabelL v z.1 z.2 f) * star (uns (s14LabelL v z.1 z.2 g))))
    q

/-- The statement-15 label of a reading on any label. -/
noncomputable def s15LabelL (v : String → Nat) (aenv : ArrEnv) (q : R15 v) (f : Nat → Bool) :
    Nat → Bool :=
  Sum.elim
    (fun z : Fin (2 ^ (v "ell" + 1)) × R14 v ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
      (rec2 v) (v "ell" + 1) z.1.val (out2 v aenv (s14LabelL v z.2.1 z.2.2 f)))
    (fun z : R14 v ↦ s14LabelL v z.1 z.2 f) q

section terms
variable (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
  (m2 : Fin (2 ^ (v "ell" + 1))) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1))
  (i j : Fin (2 ^ v "dim"))

theorem s14Vented_eq :
    s14Vented v aenv table S a lab (r, m, i, j) =
      c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c14L v table r m (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  simp only [s14Vented, c14L, kL, initSign, s14g_eq]
  split_ifs <;> ring

theorem s15Vented_inl :
    s15Vented v aenv table S a lab (Sum.inl (m2, (r, m, i, j))) =
      c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c15L v aenv table (Sum.inl (m2, (r, m))) (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  simp only [s15Vented, c15L, Sum.elim_inl, s14Label_eq]
  rw [s14Vented_eq]
  ring

theorem s15Vented_inr :
    s15Vented v aenv table S a lab (Sum.inr (r, m, i, j)) =
      c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c15L v aenv table (Sum.inr (r, m)) (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  simp only [s15Vented, c15L, Sum.elim_inr, s14Label_eq]
  rw [s14Vented_eq]
  ring

theorem s15Label_inl_f :
    s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) (Sum.inl (m2, (r, m, i, j))) =
      s15LabelL v aenv (Sum.inl (m2, (r, m))) (labelOf (v "dim") i) := rfl

theorem s15Label_inl_g :
    s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) (Sum.inl (m2, (r, m, i, j))) =
      s15LabelL v aenv (Sum.inl (m2, (r, m))) (labelOf (v "dim") j) := rfl

theorem s15Label_inr_f :
    s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) (Sum.inr (r, m, i, j)) =
      s15LabelL v aenv (Sum.inr (r, m)) (labelOf (v "dim") i) := rfl

theorem s15Label_inr_g :
    s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) (Sum.inr (r, m, i, j)) =
      s15LabelL v aenv (Sum.inr (r, m)) (labelOf (v "dim") j) := rfl

end terms

/-- The vented statement 3-23 sum, regrouped by readings over the statement-4 matrix entries. -/
theorem vented_regroup (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (U : (Nat → Bool) → Nat → Bool) :
    ∑ y : S15I v, s15Vented v aenv table S a lab y •
        outerOf (v "dim") (U (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y))
          (U (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y)) =
      ∑ q : R15 v, ∑ i : Fin (2 ^ v "dim"), ∑ j : Fin (2 ^ v "dim"),
        c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
          (superOf (v "dim") S a lab) i j •
        (c15L v aenv table q (labelOf (v "dim") i) (labelOf (v "dim") j) •
          outerOf (v "dim") (U (s15LabelL v aenv q (labelOf (v "dim") i)))
            (U (s15LabelL v aenv q (labelOf (v "dim") j)))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, s15Vented_inl, s15Vented_inr,
    s15Label_inl_f, s15Label_inl_g, s15Label_inr_f, s15Label_inr_g, smul_smul]

/-- An admitted statement-4 input label: its lookup and subtraction output meets the extended
cells. -/
theorem lsLabel_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    (f : Nat → Bool) (hpp : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
    (hrec : ∀ k < lkRecords v, f (v "cb" + k) = false) (hin : mxSubInput v table f)
    (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, f p.1 = p.2) :
    Meets (extCells v) (lsLabel v aenv f) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let Lk := HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have hpost := mx_lookup_post_input v h (arrAt aenv "Tanf") table f hpp hrec hin
  have hc : ∀ j, j ≤ v "ell" - 1 + 1 → Lk (v "helpBase" + 3 * j + 2) = false := fun j hj ↦ by
    simpa only [Nat.add_assoc] using hpost.1 j (by omega)
  have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
      (hhi : v "helpBase" + 3 * (v "ell" + 2) ≤ q) : lsLabel v aenv f q = f q := by
    unfold lsLabel
    rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
    exact HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec q hq
      (by change q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q; omega)
      (fun j hj ↦ by
        change j < v "ell" + 1 at hj
        change q ≠ v "helpBase" + 3 * j
        omega)
  have hcl' (p : Nat × Bool) (hp' : p ∈ recAB v ++ recFix v ++ recsAfterAB v) : f p.1 = p.2 :=
    hcl p (by simp only [List.mem_append] at hp' ⊢; tauto)
  have hfitE := extCells_fit v h
  intro p hp'
  simp only [extCells, List.mem_append] at hp'
  rcases hp' with ((((hcz | hfl) | hab) | hfx) | (hlt | hpz))
  · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hcz
    simp only [Nat.zero_testBit]
    unfold lsLabel
    rw [show v "helpBase" + 2 + 3 * k = v "helpBase" + 3 * k + 2 by omega]
    exact final_carry _ _ _ hc k (by omega)
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    unfold lsLabel
    rw [final_rest _ _ _ hc _ (fun j hj ↦ by simp only [flag]; omega)]
    have hfq : flag v < v "dim" := flagC_fit v h (flag v, false) (by simp [flagC])
    exact (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec _ hfq
      (by change flag v < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ flag v
          simp only [flag]; omega)
      (fun j hj ↦ by
        change j < v "ell" + 1 at hj
        change flag v ≠ v "helpBase" + 3 * j
        simp only [flag]; omega)).trans (hcl (flag v, false) (by simp [flagC]))
  · have hq := hfitE p (by simp only [extCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hab
    dsimp only at hq ⊢
    rw [keep _ hq (by omega) (by omega)]
    exact hcl' (release v + 2 * v "ell" + 1 + k, false)
      (List.mem_append_left _ (List.mem_append_left _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
  · simp only [recFix, List.mem_singleton] at hfx
    subst hfx
    have hq : fixup v < v "dim" := recFix_fit v h (fixup v, false) (by simp [recFix])
    dsimp only at hq ⊢
    rw [keep _ hq (by unfold fixup; omega) (by unfold fixup; omega)]
    exact hcl' (fixup v, false) (by simp [recFix])
  · have hq := hfitE p (by simp only [extCells, List.mem_append]; tauto)
    have hgt := laterCells_gt v h p hlt
    rw [keep _ hq (by unfold fixup at hgt; omega) (by unfold fixup at hgt; omega)]
    exact hcl' p (List.mem_append_right _ hlt)
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    dsimp only
    unfold lsLabel
    rw [final_rest _ _ _ hc _ (fun j hj ↦ by omega)]
    exact HoareLookupWriters.label_pp lv _ _ _ k hk

#verify_clean s14Vented_eq
#verify_clean s15Vented_inl
#verify_clean s15Vented_inr
#verify_clean vented_regroup
#verify_clean lsLabel_meets

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported pairSum pairKernel)
open scoped BigOperators ComplexOrder

/-- The extended cells avoid the lookup and subtraction records. -/
theorem extCells_rs (v : String → Nat) (h : Layout v) :
    ∀ p ∈ extCells v, ∀ w ∈ subRecs v ++ lkRecs v, p.1 ≠ w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  intro p hp' w hw
  have hw' := mem_lsRecs v w hw
  simp only [extCells, List.mem_append] at hp'
  rcases hp' with ((((hcz | hfl) | hab) | hfx) | (hlt | hpz))
  · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hcz
    dsimp only
    omega
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    simp only [flag]
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hab
    dsimp only
    omega
  · simp only [recFix, List.mem_singleton] at hfx
    subst hfx
    unfold fixup
    omega
  · have := laterCells_gt v h p hlt
    unfold fixup at this
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    dsimp only
    omega

/-- A statement-15 side keeps the lookup and subtraction records. -/
theorem s15LabelL_rs (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f : Nat → Bool) (hf : Meets (extCells v) f) (w : Nat)
    (hw : v "cb" ≤ w ∧ w < release v + v "ell") (hwd : w < v "dim") :
    s15LabelL v aenv q f w = f w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
      (out2 v aenv (s14LabelL v r m f)) w = f w
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
        (fun k hk ↦ by unfold rec2; omega),
      out2_off v h aenv _ (s14_transfer v h r m f hf) w hwd (Or.inl (by omega))
        (fun j hj ↦ by omega)]
    exact s14LabelL_rs v h r m f w hw hwd
  · exact s14LabelL_rs v h r m f w hw hwd

/-- A statement-15 side of an admitted label is clean on the records forgotten through the
suffix. -/
theorem s15LabelL_R (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f : Nat → Bool) (hf : Meets (extCells v) f) (w : Nat) (hw : w ∈ relRecs v ++ condRecs v) :
    s15LabelL v aenv q f w = false := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have post (p : Nat × Bool) (hp' : p ∈ recL2 v ++ recCmp v ++ recRelL v ++ recRelH v) :
      p ∈ postCells v := by
    simp only [postCells, List.mem_append] at hp' ⊢
    tauto
  have hs14 (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) : s14LabelL v r m f w = false := by
    rcases List.mem_append.mp hw with hw | hw
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      by_cases hl : w < records v + 5 * v "ell" + 5 + relW v
      · exact s14_transfer v h r m f hf (w, false) (post _ (by
          simp only [List.mem_append]
          left; right
          exact (mem_zeroBandCells _ _ _).mpr ⟨w - (records v + 5 * v "ell" + 5), by omega,
            by rw [show records v + 5 * v "ell" + 5 + (w - (records v + 5 * v "ell" + 5)) = w by
              omega]⟩))
      · exact s14_transfer v h r m f hf (w, false) (post _ (by
          simp only [List.mem_append]
          right
          exact (mem_zeroBandCells _ _ _).mpr ⟨w - (records v + 5 * v "ell" + 5 + relW v),
            by omega, by rw [show records v + 5 * v "ell" + 5 + relW v +
              (w - (records v + 5 * v "ell" + 5 + relW v)) = w by omega]⟩))
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
      exact s14_transfer v h r m f hf _ (post _ (by
        simp only [List.mem_append]
        left; left; right
        exact (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
      exact s14_transfer v h r m f hf _ (post _ (by
        simp only [List.mem_append]
        left; left; left
        exact (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
      exact s14LabelL_recAB v h r m f k hk
  have hb : release v + 2 * v "ell" + 1 ≤ w ∧ w < v "dim" ∧
      (w < records v + 4 * v "ell" + 4 ∨ records v + 5 * v "ell" + 5 ≤ w) := by
    rcases List.mem_append.mp hw with hw | hw
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      omega
    rcases List.mem_append.mp hw with hw | hw
    all_goals try rcases List.mem_append.mp hw with hw | hw
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
      have := recMx2_fit v h (records v + 4 * v "ell" + 4 + v "ell", false)
        ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
      simp only at this
      omega
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
      (out2 v aenv (s14LabelL v r m f)) w = false
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
        (fun k hk ↦ by unfold rec2; omega),
      out2_off v h aenv _ (s14_transfer v h r m f hf) w hb.2.1 (Or.inl (by omega))
        (fun j hj ↦ by omega)]
    exact hs14 r m
  · exact hs14 r m

/-- A statement-15 side reads its admitted label only off the lookup and subtraction
records. -/
theorem s15LabelL_congr (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f f' : Nat → Bool) (hf : Meets (extCells v) f) (hf' : Meets (extCells v) f')
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w)
    (w : Nat) (hw : w < v "dim") (hwr : w < v "cb" ∨ release v + v "ell" ≤ w) :
    s15LabelL v aenv q f w = s15LabelL v aenv q f' w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · exact branch_congr _ _ _ _ _ _ _ (by decide) (fun a b _ _ ↦ by unfold rec2; omega) w
      (fun _ _ ↦ out2_congr v h aenv _ _ (s14_transfer v h r m f hf)
        (s14_transfer v h r m f' hf')
        (fun w' hw' hwr' ↦ s14LabelL_congr v h r m f f' hff w' hw' hwr') w hw hwr)
  · exact s14LabelL_congr v h r m f f' hff w hw hwr

/-- The vented statement-15 coefficient reads its admitted labels only off the lookup and
subtraction records. -/
theorem c15L_congr (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    (q : R15 v) (f g f' g' : Nat → Bool)
    (hf : Meets (extCells v) f) (hg : Meets (extCells v) g)
    (hf' : Meets (extCells v) f') (hg' : Meets (extCells v) g')
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w)
    (hgg : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → g w = g' w) :
    c15L v aenv table q f g = c15L v aenv table q f' g' := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hslot : release v + v "ell" ≤ v "cb" + v "rOff" := by
    have := h.slot_above
    unfold bandWidth at this
    unfold release
    omega
  have hsd : v "cb" + v "rOff" < v "dim" := by
    have := h.slot_top; have := h.rec_dim; omega
  have hq1 : fixup v + 1 < v "dim" := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have obs (u u' : Nat → Bool) (hu : Meets (extCells v) u) (hu' : Meets (extCells v) u')
      (huu : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → u w = u' w)
      (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :
      s14gL v r m u (v "cb" + v "rOff") = s14gL v r m u' (v "cb" + v "rOff") ∧
      ewWord (v "addrBase") (2 * v "w3") u = ewWord (v "addrBase") (2 * v "w3") u' ∧
      bitWord (fun k ↦ u (v "helpBase" + (3 * k + 1))) (v "ell" + 1) =
        bitWord (fun k ↦ u' (v "helpBase" + (3 * k + 1))) (v "ell" + 1) ∧
      s14LabelL v r m u (fixup v + 1) = s14LabelL v r m u' (fixup v + 1) ∧
      HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
          (out2 v aenv (s14LabelL v r m u)) =
        HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
          (out2 v aenv (s14LabelL v r m u')) := by
    have ho (w : Nat) (hw : w < v "helpBase" + 3 * (v "ell" + 1)) :
        out2 v aenv (s14LabelL v r m u) w = out2 v aenv (s14LabelL v r m u') w :=
      out2_congr v h aenv _ _ (s14_transfer v h r m u hu) (s14_transfer v h r m u' hu')
        (fun w' hw' hwr' ↦ s14LabelL_congr v h r m u u' huu w' hw' hwr') w (by omega)
        (Or.inl (by omega))
    refine ⟨s14gL_congr v h r m u u' huu _ hsd (Or.inr hslot),
      bitWord_congr _ _ _ (fun t ht ↦ huu _ (by omega) (Or.inl (by omega))),
      bitWord_congr _ _ _ (fun k hk ↦ huu _ (by omega) (Or.inl (by omega))),
      s14LabelL_congr v h r m u u' huu _ hq1 (Or.inr (by omega)), ?_⟩
    unfold HoareCompareConsume.strictPhase
    rw [bitWord_congr (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "helpBase" + (3 * k + 1)))
        (fun k ↦ out2 v aenv (s14LabelL v r m u') (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
        (fun k hk ↦ ho _ (by omega)),
      bitWord_congr (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "helpBase" + 3 * k))
        (fun k ↦ out2 v aenv (s14LabelL v r m u') (v "helpBase" + 3 * k)) (v "ell" + 1)
        (fun k hk ↦ ho _ (by omega))]
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · obtain ⟨e1, e2, e3, e4, e5⟩ := obs f f' hf hf' hff r m
    obtain ⟨g1, g2, g3, g4, g5⟩ := obs g g' hg hg' hgg r m
    simp only [c15L, c14L, kL, Sum.elim_inl, e1, e2, e3, e4, e5, g1, g2, g3, g4, g5]
  · obtain ⟨e1, e2, e3, e4, e5⟩ := obs f f' hf hf' hff r m
    obtain ⟨g1, g2, g3, g4, g5⟩ := obs g g' hg hg' hgg r m
    simp only [c15L, c14L, kL, Sum.elim_inr, e1, e2, e3, e4, g1, g2, g3, g4]

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
  (hin : ∀ x ∈ S, mxSubInput v table (lab x))
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))


include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows hA hB in
/-- Statements 3-23 of the strict reverse step on the input family: forgetting also the first
lookup's and the subtraction's records, the vented marginal is a sum over the readings of
the input pairs carried through the lookup and subtraction output labels. -/
theorem step_family :
    let L := fun x ↦ lsLabel v aenv (lab x)
    let U := HoareLoop3CoherentCopies.uncopied v
    forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (∑ q : R15 v, ∑ x ∈ S, ∑ x' ∈ S,
          (a x * star (a x') * c15L v aenv table q (L x) (L x')) •
            outerOf (v "dim") (U (s15LabelL v aenv q (L x))) (U (s15LabelL v aenv q (L x')))) := by
  intro L U
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  let K := (relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v)
  let rs := subRecs v ++ lkRecs v
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let tau := superOf (v "dim") S a L
  have hmax : records v + 4 * v "ell" + 4 + v "ell" < v "dim" :=
    recMx2_fit v h (records v + 4 * v "ell" + 4 + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
  have hrsb (w : Nat) (hw : w ∈ rs) : v "cb" ≤ w ∧ w < release v + v "ell" := mem_lsRecs v w hw
  have hrsd : ∀ w ∈ rs, w < v "dim" := fun w hw ↦ by have := hrsb w hw; omega
  have hK : ∀ w ∈ K, w < v "dim" := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hw
        exact hw.1.1
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      all_goals
        obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
    · exact hrsd w hw
  have notrs (w : Nat) (hw : w ∉ rs) (hwd : w < v "dim") :
      w < v "cb" ∨ release v + v "ell" ≤ w := by
    by_contra hc
    push Not at hc
    apply hw
    by_cases hl : w < release v
    · exact List.mem_append_right _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨w - v "cb", by omega, by omega⟩)
    · exact List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨w - release v, by omega, by omega⟩)
  let Adm := Meets (extCells v)
  have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ rs → f w = f' w) → Adm f → Adm f' :=
    ReadoutGraphSupport.meets_invariant rs (extCells v) (extCells_fit v h) (extCells_rs v h)
  let G := fun (q : R15 v) (f g : Nat → Bool) ↦ forgetRest (v "dim") K
    (c15L v aenv table q f g • outerOf (v "dim") (U (s15LabelL v aenv q f))
      (U (s15LabelL v aenv q g)))
  have Urs (q : R15 v) (f : Nat → Bool) (hf : Adm f) (w : Nat) (hw : w ∈ rs) :
      U (s15LabelL v aenv q f) w = f w := by
    have := hrsb w hw
    simp only [U]
    rw [HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega))]
    exact s15LabelL_rs v h aenv q f hf w this (hrsd w hw)
  have UR (q : R15 v) (f : Nat → Bool) (hf : Adm f) (w : Nat)
      (hw : w ∈ relRecs v ++ condRecs v) : U (s15LabelL v aenv q f) w = false := by
    have hwd := hK w (List.mem_append_left _ hw)
    have hb : release v + 2 * v "ell" + 1 ≤ w := by
      rcases List.mem_append.mp hw with hw | hw
      · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      all_goals try rcases List.mem_append.mp hw with hw | hw
      all_goals
        obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
    simp only [U]
    rw [HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega))]
    exact s15LabelL_R v h aenv q f hf w hw
  have Ucongr (q : R15 v) (f f' : Nat → Bool) (hf : Adm f) (hf' : Adm f')
      (hff : ∀ w, w < v "dim" → w ∉ rs → f w = f' w) (w : Nat) (hw : w < v "dim")
      (hwr : w ∉ rs) : U (s15LabelL v aenv q f) w = U (s15LabelL v aenv q f') w := by
    have hff' : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w :=
      fun w hw hwr' ↦ hff w hw (fun hm ↦ by have := hrsb w hm; omega)
    simp only [U]
    by_cases hc : w < v "cb"
    · exact uncopied_congr v h _ _
        (fun w' hw' ↦ s15LabelL_congr v h aenv q f f' hf hf' hff' w' (by omega)
          (Or.inl hw')) w hc
    · rw [HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega)),
        HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega))]
      exact s15LabelL_congr v h aenv q f f' hf hf' hff' w hw (notrs w hwr hw)
  have hG0 (q : R15 v) : ∀ f g, Adm f → Adm g → (∃ w ∈ rs, f w ≠ g w) → G q f g = 0 := by
    intro f g hf hg ⟨w, hw, hne⟩
    show forgetRest (v "dim") K (c15L v aenv table q f g • _) = 0
    rw [FormalRV.QParamSpec.BasisForget.forgetRest_smul,
      forgetRest_outerOf_zero K hK _ _ w (List.mem_append_right _ hw)
        (by rw [Urs q f hf w hw, Urs q g hg w hw]; exact hne), smul_zero]
  have hG1 (q : R15 v) : ∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
      (∀ w, w < v "dim" → w ∉ rs → f w = f' w ∧ g w = g' w) →
      (∀ w ∈ rs, f w = g w) → (∀ w ∈ rs, f' w = g' w) → G q f g = G q f' g' := by
    intro f g f' g' hf hg hf' hg' hoff hfg hfg'
    have hff : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → f w = f' w :=
      fun w hw hwr ↦ (hoff w hw (fun hm ↦ by have := hrsb w hm; omega)).1
    have hgg : ∀ w, w < v "dim" → (w < v "cb" ∨ release v + v "ell" ≤ w) → g w = g' w :=
      fun w hw hwr ↦ (hoff w hw (fun hm ↦ by have := hrsb w hm; omega)).2
    show forgetRest (v "dim") K (c15L v aenv table q f g • _) =
      forgetRest (v "dim") K (c15L v aenv table q f' g' • _)
    rw [c15L_congr v h aenv table q f g f' g' hf hg hf' hg' hff hgg,
      FormalRV.QParamSpec.BasisForget.forgetRest_smul,
      FormalRV.QParamSpec.BasisForget.forgetRest_smul]
    congr 1
    apply forgetRest_outerOf_congr K hK
    · intro w hw hwK
      exact Ucongr q f f' hf hf' (fun w hw hr ↦ (hoff w hw hr).1) w hw
        (fun hm ↦ hwK (List.mem_append_right _ hm))
    · intro w hw hwK
      exact Ucongr q g g' hg hg' (fun w hw hr ↦ (hoff w hw hr).2) w hw
        (fun hm ↦ hwK (List.mem_append_right _ hm))
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · rw [UR q f hf w hw, UR q g hg w hw]
      · rw [Urs q f hf w hw, Urs q g hg w hw]
        exact hfg w hw
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · rw [UR q f' hf' w hw, UR q g' hg' w hw]
      · rw [Urs q f' hf' w hw, Urs q g' hg' w hw]
        exact hfg' w hw
  have hsuppRho : Supported Adm rho :=
    ReadoutGraphSupport.supported_of_satCells (extCells v) (extCells_fit v h) rho
      (step4_cells F c v h hv aenv ht S a lab hpp hrec lookupRow subRow clean)
  have hmeetL (x : ι) (hx : x ∈ S) : Adm (L x) :=
    lsLabel_meets v h aenv table (lab x) (hpp x hx) (hrec x hx) (hin x hx)
      (fun p hp' ↦ clean x hx p (by simp only [List.mem_append] at hp' ⊢; tauto))
  have hsuppTau : Supported Adm tau := by
    have hs := ReadoutGraphSupport.supported_pairs (dim := v "dim") Adm
      (fun f f' hff hf ↦ ReadoutGraphSupport.meets_invariant [] (extCells v) (extCells_fit v h)
        (by simp) f f' (fun w hw _ ↦ hff w hw) hf)
      (S ×ˢ S) (fun p ↦ a p.1 * star (a p.2)) (fun p ↦ L p.1) (fun p ↦ L p.2)
      (fun p hp _ ↦ ⟨hmeetL p.1 (Finset.mem_product.mp hp).1,
        hmeetL p.2 (Finset.mem_product.mp hp).2⟩)
    have he : tau = ∑ p ∈ S ×ˢ S, (a p.1 * star (a p.2)) • outerOf (v "dim") (L p.1) (L p.2) := by
      show superOf (v "dim") S a L = _
      unfold superOf
      rw [← Finset.sum_product']
    rw [he]
    exact hs
  have hvent := step_vented F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow
    clean cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb copyRows hA hB
  have lin (X : R15 v → DensityMat (v "dim")) :
      forgetRest (v "dim") K (∑ q, X q) = ∑ q, forgetRest (v "dim") K (X q) :=
    c_eval_finset_sum _ _ _
  rw [FormalRV.QParamSpec.Hoare.forgetRest_append, hvent,
    ← FormalRV.QParamSpec.Hoare.forgetRest_append, vented_regroup v aenv table S a lab U]
  change forgetRest (v "dim") K _ = forgetRest (v "dim") K _
  rw [lin, lin]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_)
  have hL : forgetRest (v "dim") K (∑ i : Fin (2 ^ v "dim"), ∑ j : Fin (2 ^ v "dim"),
      rho i j • (c15L v aenv table q (labelOf (v "dim") i) (labelOf (v "dim") j) •
        outerOf (v "dim") (U (s15LabelL v aenv q (labelOf (v "dim") i)))
          (U (s15LabelL v aenv q (labelOf (v "dim") j))))) =
      pairSum (v "dim") (pairKernel (G q)) rho := by
    show _ = ∑ i, ∑ j, rho i j • G q (labelOf (v "dim") i) (labelOf (v "dim") j)
    simp only [G]
    unfold forgetRest
    simp only [c_eval_finset_sum, c_eval_smul]
  have hR : forgetRest (v "dim") K (∑ x ∈ S, ∑ x' ∈ S,
      (a x * star (a x') * c15L v aenv table q (L x) (L x')) •
        outerOf (v "dim") (U (s15LabelL v aenv q (L x))) (U (s15LabelL v aenv q (L x')))) =
      pairSum (v "dim") (pairKernel (G q)) tau := by
    show _ = pairSum (v "dim") (pairKernel (G q)) (superOf (v "dim") S a L)
    unfold superOf
    simp only [map_sum, map_smul]
    unfold forgetRest
    simp only [c_eval_finset_sum, c_eval_smul]
    refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun x' hx' ↦ ?_))
    rw [ReadoutGraphSupport.pairSum_outerOf rs Adm (G q) hrsd hAdm (hG0 q) (hG1 q) _ _
      (hmeetL x hx) (hmeetL x' hx')]
    show _ = (a x * star (a x')) • forgetRest (v "dim") K
      (c15L v aenv table q (L x) (L x') • _)
    rw [FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul]
    rfl
  rw [hL, hR,
    ← ReadoutGraphSupport.pairSum_forgetRest rs Adm (G q) hrsd hAdm (hG0 q) (hG1 q) rho
      hsuppRho,
    lookup_sub_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow,
    ReadoutGraphSupport.pairSum_forgetRest rs Adm (G q) hrsd hAdm (hG0 q) (hG1 q) tau
      hsuppTau]

end

#verify_clean extCells_rs
#verify_clean s15LabelL_rs
#verify_clean s15LabelL_R
#verify_clean s15LabelL_congr
#verify_clean c15L_congr
#verify_clean step_family

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The first table's word at an address. -/
noncomputable def anf1 (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff") addr
    (2 ^ (2 * v "w3"))

/-- A label's accumulator word on rail 1. -/
def accW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) (v "ell" + 1)

/-- A label's address word. -/
def addrW (v : String → Nat) (f : Nat → Bool) : Nat := ewWord (v "addrBase") (2 * v "w3") f

/-- A word read back from its own low bits. -/
theorem bitWord_testBit_mod (n w : Nat) : bitWord (fun k ↦ n.testBit k) w = n % 2 ^ w := by
  apply (bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro j hj
  rw [Nat.testBit_mod_two_pow]
  simp [hj]

/-- The readout sign of the zero word. -/
theorem sign_word_zero (W m : Nat) : ReadoutGraphFamily.sign W m 0 = 1 := by
  rw [sign_eq_prod]
  exact Finset.prod_eq_one (fun k _ ↦ by simp)

section labels
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
  (hpp : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
  (hrec : ∀ k < lkRecords v, f (v "cb" + k) = false)
  (h0 : ∀ k < v "ell" + 1, f (v "helpBase" + 3 * k) = false)
  (hcar : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false)
include h hpp hrec hcar

/-- The first lookup and the subtraction keep every wire off the helper and product band. -/
theorem lsLabel_keep (q : Nat) (hq : q < v "dim")
    (hlo : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hhelp : v "helpBase" + 3 * (v "ell" + 1) ≤ q) : lsLabel v aenv f q = f q := by
  let lv := lookupValues v (v "tOff") (v "cb")
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have keepLk (w : Nat) (hw : w < v "dim")
      (hwp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w)
      (hwr : ∀ j < v "ell" + 1, w ≠ v "helpBase" + 3 * j) :
      HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical lv f) w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w; omega)
      (fun j hj ↦ by change j < v "ell" + 1 at hj; change w ≠ v "helpBase" + 3 * j; exact hwr j hj)
  have hc : ∀ j, j ≤ v "ell" - 1 + 1 → HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
      (HoareLookupConsume.canonical lv f) (v "helpBase" + 3 * j + 2) = false := fun j hj ↦ by
    rw [keepLk _ (by omega) (Or.inl (by omega)) (fun i hi ↦ by omega)]
    simpa only [Nat.add_assoc] using hcar j (by omega)
  unfold lsLabel
  rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
  exact keepLk q hq hlo (fun j hj ↦ by omega)

include h0 in
/-- The first lookup and the subtraction leave the table word plus the accumulator on rail 1. -/
theorem lsLabel_rail1 (j : Nat) (hj : j < v "ell" + 1) :
    lsLabel v aenv f (v "helpBase" + (3 * j + 1)) =
      (anf1 v aenv (addrW v f) + accW v f).testBit j := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let Lk := HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have keepLk (w : Nat) (hw : w < v "dim") (hwp : w < v "ppBase")
      (hwr : ∀ j < v "ell" + 1, w ≠ v "helpBase" + 3 * j) : Lk w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w; omega)
      (fun j hj ↦ by change j < v "ell" + 1 at hj; change w ≠ v "helpBase" + 3 * j; exact hwr j hj)
  have hc : ∀ i, i ≤ v "ell" - 1 + 1 → Lk (v "helpBase" + 3 * i + 2) = false := fun i hi ↦ by
    rw [keepLk _ (by omega) (by omega) (fun k hk ↦ by omega)]
    simpa only [Nat.add_assoc] using hcar i (by omega)
  have ha0 : ∀ i, i ≤ v "ell" - 1 + 1 →
      Lk (v "helpBase" + 3 * i) = (anf1 v aenv (addrW v f)).testBit i := by
    intro i hi
    have e : Lk (v "helpBase" + 3 * i) =
        (xorNN (v "ell" + 1) (bitWord (fun t ↦ f (v "helpBase" + 3 * t)) (v "ell" + 1))
          (anf1 v aenv (addrW v f))).testBit i :=
      HoareLookupWriters.label_position lv hl _ _ _ i (by change i < v "ell" + 1; omega)
    rw [e, testBit_xorNN _ _ _ _ (by omega), testBit_bitWord _ _ _ (by omega), h0 i (by omega),
      Bool.false_xor]
  have hb : ∀ i, i ≤ v "ell" - 1 + 1 →
      Lk (v "helpBase" + 3 * i + 1) = (accW v f).testBit i := by
    intro i hi
    rw [keepLk _ (by omega) (by omega) (fun k hk ↦ by omega)]
    unfold accW
    rw [testBit_bitWord _ _ _ (by omega)]
    simp only [Nat.add_assoc]
  unfold lsLabel
  rw [show v "helpBase" + (3 * j + 1) = v "helpBase" + 3 * j + 1 by omega]
  exact final_target_sum _ _ _ hc _ _ ha0 hb j (by omega)

include h0 in
theorem lsLabel_accW :
    accW v (lsLabel v aenv f) = (anf1 v aenv (addrW v f) + accW v f) % 2 ^ (v "ell" + 1) := by
  apply (bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro j hj
  rw [lsLabel_rail1 v h aenv f hpp hrec h0 hcar j hj, Nat.testBit_mod_two_pow]
  simp [hj]

theorem lsLabel_addrW : addrW v (lsLabel v aenv f) = addrW v f := by
  have hh := h.help_addr; have ha := h.addr_pp; have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  apply bitWord_congr
  intro t ht
  exact lsLabel_keep v h aenv f hpp hrec hcar _ (by omega) (Or.inl (by omega)) (by omega)

end labels

/-- The flag-corrected side reads the flag correction and keeps rail 0 clear, the add-back
result on rail 1 and the address. -/
theorem s14LabelL_facts (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (u : Nat → Bool) :
    s14LabelL v r m u (fixup v + 1) = xor (m.val.testBit 0) (u (v "cb" + v "rOff")) ∧
      (∀ k < v "ell" + 1, s14LabelL v r m u (v "helpBase" + 3 * k) = false) ∧
      (∀ k < v "ell" + 1, s14LabelL v r m u (v "helpBase" + (3 * k + 1)) =
        (result (v "ell") (v "modulus") (accW v u)).testBit k) ∧
      addrW v (s14LabelL v r m u) = addrW v u ∧
      s14gL v r m u (v "cb" + v "rOff") = u (v "cb" + v "rOff") := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hslot : fixup v < v "cb" + v "rOff" := by
    have := h.slot_above
    unfold bandWidth at this
    unfold fixup release
    omega
  have hsd : v "cb" + v "rOff" < v "dim" := by
    have := h.slot_top; have := h.rec_dim; omega
  have hsaved : s14gL v r m u (v "cb" + v "rOff") = u (v "cb" + v "rOff") :=
    addback_readout_off v u r.val _ m.val _ hsd (Or.inr (by omega)) (Or.inr hslot)
  refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, hsaved⟩
  · unfold s14LabelL
    rw [update_eq, hsaved]
  · unfold s14LabelL
    rw [update_neq _ _ _ _ (by unfold fixup; omega)]
    have := addback_helper v h u r.val (result (v "ell") (v "modulus") (accW v u)) m.val k 0 hk
      (by decide)
    simpa using this
  · unfold s14LabelL
    rw [update_neq _ _ _ _ (by unfold fixup; omega)]
    have := addback_helper v h u r.val (result (v "ell") (v "modulus") (accW v u)) m.val k 1 hk
      (by decide)
    simpa using this
  · apply bitWord_congr
    intro t ht
    show s14LabelL v r m u (v "addrBase" + t) = u (v "addrBase" + t)
    unfold s14LabelL
    rw [update_neq _ _ _ _ (by unfold fixup; omega)]
    exact addback_readout_off v u r.val _ m.val _ (by omega) (Or.inr (by omega))
      (Or.inl (by omega))

/-- The strict comparison phase of the second lookup's output on a flag-corrected side reads
the add-back result against the second table's word. -/
theorem strict_on_side (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) (u : Nat → Bool)
    (hu : Meets (postCells v) (s14LabelL v r m u))
    (ht2 : table2 v aenv (addrW v u) < 2 ^ (v "ell" + 1)) :
    HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
        (out2 v aenv (s14LabelL v r m u)) =
      if result (v "ell") (v "modulus") (accW v u) < table2 v aenv (addrW v u) then -1 else 1 := by
  let lv := lookup2Values v
  let cb2 := release v + 3 * v "ell" + 3
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hfit2 : cb2 + lkRecords v ≤ v "dim" := by
    have hb := (geo v h).2.2.2.1
    dsimp only [cb2]
    unfold release lkRecords bandWidth at *
    omega
  have hcb2 : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := lookup_layout v h (v "tOff" + 2 ^ (2 * v "w3")) cb2 hcb2 hfit2
  obtain ⟨_, hr0, hr1, hadr, _⟩ := s14LabelL_facts v h r m u
  have hres : result (v "ell") (v "modulus") (accW v u) < 2 ^ (v "ell" + 1) := by
    unfold result
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have w1 : bitWord (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "helpBase" + (3 * k + 1)))
      (v "ell" + 1) = result (v "ell") (v "modulus") (accW v u) := by
    apply (bitWord_eq_iff _ _ _ hres).mpr
    intro k hk
    rw [out2_off v h aenv _ hu (v "helpBase" + (3 * k + 1)) (by omega) (Or.inr (by omega))
      (fun j hj ↦ by omega), hr1 k hk]
  have w0 : bitWord (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "helpBase" + 3 * k))
      (v "ell" + 1) = table2 v aenv (addrW v u) := by
    apply (bitWord_eq_iff _ _ _ ht2).mpr
    intro k hk
    have e : out2 v aenv (s14LabelL v r m u) (v "helpBase" + 3 * k) =
        (xorNN (v "ell" + 1)
          (bitWord (fun j ↦ s14LabelL v r m u (v "helpBase" + 3 * j)) (v "ell" + 1))
          (table2 v aenv (addrW v (s14LabelL v r m u)))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e, testBit_xorNN _ _ _ _ hk, testBit_bitWord _ _ _ hk, hr0 k hk, Bool.false_xor, hadr]
  unfold HoareCompareConsume.strictPhase
  rw [w1, w0]

#verify_clean bitWord_testBit_mod
#verify_clean sign_word_zero
#verify_clean lsLabel_keep
#verify_clean lsLabel_rail1
#verify_clean lsLabel_accW
#verify_clean lsLabel_addrW
#verify_clean s14LabelL_facts
#verify_clean strict_on_side

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
