import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepVentPhases
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictFamily

/-!
# Fourth-loop step: lookup and subtraction on the input family

This module carries the fourth-loop step's lookup and subtraction on the input family (`lookup_sub_marginal`),
gives congruences of the step labels off the lookup and subtraction records, and defines the label-level
coefficients `c14L` and `c15L`. `vented_regroup` regroups the vented sum by readings over the statement-4
matrix entries.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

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
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor addAct_congr
  forgetRest_outerOf_congr forgetRest_outerOf_zero branch_congr recordProj
  forgetLin cascade_congr)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ReadoutGraphSupport (evalLin marginal_stage)
open scoped BigOperators ComplexOrder

/-- The first lookup's records. -/
def lkRecs (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (v "cb") (lk v)

/-- The subtraction's records. -/
def subRecs (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (recordBase v) (v "f")

/-- The first lookup's word after an initial rail-0 word. -/
noncomputable def outTable (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    (addr : Nat) : Nat :=
  xorNN (v "f" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1) (v "tOff") addr
      (2 ^ (v "w4")))

/-- The first lookup and the subtraction on one input label. -/
noncomputable def lsLabel (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  addAct (v "accBase") (v "f" - 1)
    (HoareLookupConsume.familyLabel false (HoareLoop4LookupContract.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4LookupContract.values v) f))

/-- Statements 3-4 on the input family, through the parsed lookup and subtraction rows: the
retained marginal over both callees' records is the family of their output labels. -/
theorem lookup_sub_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    forgetRest (v "dim") (subRecs v ++ lkRecs v)
        (c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
          (superOf (v "dim") S a lab)) =
      forgetRest (v "dim") (subRecs v ++ lkRecs v)
        (superOf (v "dim") S a (fun x ↦ lsLabel v aenv (lab x))) := by
  let lv := HoareLoop4LookupContract.values v
  let Lk := fun f ↦ HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hend : v "cb" + lk v = recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hfitS : recordBase v + v "f" ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v + (v "f" - 1), false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f" - 1, by omega, rfl⟩)
    simp only at hf
    omega
  have hfitM : recordBase v + v "f" + (v "f" + 1) ≤ v "dim" := by
    have hf := recMx1_fit v h (recordBase v + v "f" + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
    simp only at hf
    omega
  have hlk (q : Nat) (hq : q ∈ lkRecs v) : v "cb" ≤ q ∧ q < recordBase v := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hsb (q : Nat) (hq : q ∈ subRecs v) : recordBase v ≤ q ∧ q < recordBase v + v "f" := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lk v ≤ v "dim" := by omega
  have he1 := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv)
    lv (HoareLookupWriters.argumentCtx_values c lv)
    (HoareLoop4LookupContract.lookup_layout v h.guard)
    (arrAt aenv "Tanf") ht S a lab hpp hrec (lkRecs v)
    (by
      intro q hlo hhi
      change v "cb" ≤ q at hlo
      change q < v "cb" + lk v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr ⟨q - v "cb", by omega, by omega⟩)
    (lookup1Cmd v aenv) lookupRow
  let sigma := c_eval (lookup1Cmd v aenv) (superOf (v "dim") S a lab)
  have hpost (x : ι) (hx : x ∈ S) : mxSubInput v (outTable v aenv table) (Lk (lab x)) :=
    mx_lookup_post_input v h (arrAt aenv "Tanf") table (lab x) (hpp x hx) (hrec x hx) (hin x hx)
  have hsupp : ReadoutGraphSupport.Supported (mxSubInput v (outTable v aenv table)) sigma :=
    mx_input_of_lookup F c v h aenv ht S a lab (outTable v aenv table) hpp hrec hpost lookupRow
  have hlkdim : ∀ q ∈ lkRecs v, q < v "dim" := fun q hq ↦ by have := hlk q hq; omega
  have hsbdim : ∀ q ∈ subRecs v, q < v "dim" := fun q hq ↦ by have := hsb q hq; omega
  have notlk (q : Nat) (hq : q < v "cb" ∨ recordBase v ≤ q) : q ∉ lkRecs v := fun hm ↦ by
    have := hlk q hm; omega
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "accBase") (v "f") (recordBase v) := by
    have := acc_addr v h; have := h.addr_pp; have := h.pp_top; have := h.top_cb
    have := (HoareLoop4StepCoherent.bands v h).1
    exact ⟨by omega, by omega, hfitS⟩
  have carry (f : Nat → Bool) (hf : mxSubInput v (outTable v aenv table) f) :
      ∀ j, j ≤ v "f" - 1 + 1 → f (v "accBase" + 3 * j + 2) = false := fun j hj ↦ by
    simpa only [Nat.add_assoc] using! hf.1 j (by omega)
  have stage := marginal_stage (lkRecs v) (subRecs v) hlkdim hsbdim
    (mxSubInput v (outTable v aenv table))
    (fun f f' hoff hf ↦ by
      have e (q : Nat) (hq : q < v "dim") (hn : q < v "cb" ∨ recordBase v ≤ q) : f' q = f q :=
        (hoff q hq (notlk q hn)).symm
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [e _ (by omega) (Or.inl (by omega))]; exact hf.1 k hk
      · rw [e _ (by omega) (Or.inr (by omega))]; exact hf.2.1 k hk
      · rw [e _ (by omega) (Or.inr (by omega))]; exact hf.2.2.1 k hk
      · have haddr : bitWord (fun t ↦ f' (v "addrBase" + t)) (v "w4") =
            bitWord (fun t ↦ f (v "addrBase" + t)) (v "w4") :=
          bitWord_congr _ _ _ (fun t ht ↦ e _ (by omega) (Or.inl (by omega)))
        rw [e _ (by omega) (Or.inl (by omega)), haddr]
        exact hf.2.2.2 k hk)
    (evalLin (subCmd v)) (fun _ _ ↦ (1 : ℂ)) (addAct (v "accBase") (v "f" - 1))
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
          ⟨q - recordBase v, by omega, by omega⟩))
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

#verify_clean lookup_sub_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor addAct_congr
  forgetRest_outerOf_congr forgetRest_outerOf_zero branch_congr recordProj
  forgetLin cascade_congr)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The lookup and subtraction record wires. -/
theorem mem_lsRecs (v : String → Nat) (w : Nat) (hw : w ∈ subRecs v ++ lkRecs v) :
    v "cb" ≤ w ∧ w < recordBase v + v "f" := by
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hrel : recordBase v = v "cb" + lk v := by
    unfold HoareLoop4AdderReadout.recordBase lk; omega
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
    omega
  · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
    omega

/-- The add-back output reads only the label off the lookup and subtraction records. -/
theorem s14gL_congr (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f f' : Nat → Bool)
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w)
    (q : Nat) (hq : q < v "dim") (hqr : q < v "cb" ∨ recordBase v + v "f" ≤ q) :
    s14gL v r m f q = s14gL v r m f' q := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  have hb : bitWord (fun k ↦ f (v "accBase" + (3 * k + 1))) (v "f" + 1) =
      bitWord (fun k ↦ f' (v "accBase" + (3 * k + 1))) (v "f" + 1) :=
    bitWord_congr _ _ _ (fun k hk ↦ hff _ (by omega) (Or.inl (by omega)))
  have hz : (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
      (v "f" + 1) r.val f) (v "dim")).testBit q =
      (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
      (v "f" + 1) r.val f') (v "dim")).testBit q := by
    rw [testBit_bitWord _ _ _ hq, testBit_bitWord _ _ _ hq]
    exact branch_congr _ _ _ _ _ f f' (by decide) (fun a b _ _ ↦ by omega) q
      (fun _ _ ↦ hff q hq hqr)
  unfold s14gL label HoareConstAddCoherent.labIn
  rw [hb, hz]

/-- The flag-corrected side reads only the label off the lookup and subtraction records. -/
theorem s14LabelL_congr (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f f' : Nat → Bool)
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w)
    (q : Nat) (hq : q < v "dim") (hqr : q < v "cb" ∨ recordBase v + v "f" ≤ q) :
    s14LabelL v r m f q = s14LabelL v r m f' q :=
  s14gL_congr v h r m f f' hff q hq hqr

/-- The flag-corrected side keeps the lookup and subtraction records. -/
theorem s14LabelL_rs (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (w : Nat)
    (hw : v "cb" ≤ w ∧ w < recordBase v + v "f") (hwd : w < v "dim") :
    s14LabelL v r m f w = f w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  unfold s14LabelL
  simp only [s14gL, label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [ite_eq_right]
  rw [testBit_bitWord _ _ _ hwd]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

/-- The flag-corrected side clears the add-back records. -/
theorem s14LabelL_recAB (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (k : Nat) (hk : k < v "f") :
    s14LabelL v r m f (nextBase v + k) = false := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  unfold s14LabelL
  simp only [s14gL, label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-- The second lookup's output reads only its input off the lookup and subtraction records. -/
theorem out2_congr (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (u u' : Nat → Bool)
    (hu : Meets (postCells v) u) (hu' : Meets (postCells v) u')
    (huu : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → u w = u' w)
    (w : Nat) (hw : w < v "dim") (hwr : w < v "cb" ∨ recordBase v + v "f" ≤ w) :
    out2 v aenv u w = out2 v aenv u' w := by
  let lv := HoareLoop4ComparisonLookup.values v
  let cb2 := tailBase v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hfit2 : cb2 + lk v ≤ v "dim" := by
    have hbd := h.band_dim
    dsimp only [cb2]
    omega
  have hcb2 : v "ppBase" + 2 ^ (v "w4") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (v "w4")
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (v "w4"), w = v "ppBase" + j :=
      ⟨w - v "ppBase", by omega, by omega⟩
    have e1 : out2 v aenv u (v "ppBase" + j) = false := HoareLookupWriters.label_pp lv _ _ _ j hj
    have e2 : out2 v aenv u' (v "ppBase" + j) = false := HoareLookupWriters.label_pp lv _ _ _ j hj
    rw [e1, e2]
  by_cases hr0 : ∃ k < v "f" + 1, w = v "accBase" + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hr0
    have e (x : Nat → Bool) : out2 v aenv x (v "accBase" + 3 * k) =
        (xorNN (v "f" + 1) (bitWord (fun j ↦ x (v "accBase" + 3 * j)) (v "f" + 1))
          (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
            (v "tOff" + 2 ^ (v "w4")) (bitWord (fun t ↦ x (v "addrBase" + t)) (v "w4"))
            (2 ^ (v "w4")))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e u, e u', bitWord_congr _ _ _ (fun j (hj : j < v "f" + 1) ↦
        huu _ (by omega) (Or.inl (by omega))),
      bitWord_congr _ _ _ (fun t (ht : t < v "w4") ↦ huu _ (by omega) (Or.inl (by omega)))]
  have hpos : ∀ j < v "f" + 1, w ≠ v "accBase" + 3 * j := fun j hj he ↦ hr0 ⟨j, hj, he⟩
  rw [out2_off v h aenv u hu w hw (by omega) hpos, out2_off v h aenv u' hu' w hw (by omega) hpos]
  exact huu w hw hwr

#verify_clean mem_lsRecs
#verify_clean s14gL_congr
#verify_clean s14LabelL_congr
#verify_clean s14LabelL_rs
#verify_clean s14LabelL_recAB
#verify_clean out2_congr

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor addAct_congr
  forgetRest_outerOf_congr forgetRest_outerOf_zero branch_congr recordProj
  forgetLin cascade_congr)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareAddNoCarryLabels (addAct final_carry final_rest)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The readings of statements 5-14: the first readout's outcome and the add-back reading. -/
abbrev R14 (v : String → Nat) : Type := Fin (2 ^ (v "f" + 1)) × Fin (2 ^ 1)

/-- The readings through statement 15: a second-readout outcome on the selected reading, or
the unselected reading. -/
abbrev R15 (v : String → Nat) : Type := (Fin (2 ^ (v "f" + 1)) × R14 v) ⊕ R14 v

/-- The first readout's vented reading factor and the add-back readout's phase of a label. -/
noncomputable def kL (v : String → Nat) (table : Nat → Nat) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) : ℂ :=
  ReadoutGraphFamily.sign (v "f" + 1) r.val (table (ewWord (v "addrBase") (v "w4") f)) *
    (-1 : ℂ) ^ (m.val * wrap (v "f")
      (bitWord (fun k ↦ f (v "accBase" + (3 * k + 1))) (v "f" + 1)))

/-- The vented statement-14 pair coefficient on two labels. -/
noncomputable def c14L (v : String → Nat) (table : Nat → Nat) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f g : Nat → Bool) : ℂ :=
  (1 / 2 : ℂ) ^ (v "f" + 1) * (1 / 2 : ℂ) * (star (kL v table r m g) * kL v table r m f)

/-- The vented statement-15 pair coefficient on two labels. -/
noncomputable def c15L (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat) (q : R15 v)
    (f g : Nat → Bool) : ℂ :=
  let sel := fun u : Nat → Bool ↦ if u (fixSlot v) = true then (1 : ℂ) else 0
  let uns := fun u : Nat → Bool ↦ if u (fixSlot v) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
  Sum.elim
    (fun z : Fin (2 ^ (v "f" + 1)) × R14 v ↦ c14L v table z.2.1 z.2.2 f g *
      (sel (s14LabelL v z.2.1 z.2.2 f) * star (sel (s14LabelL v z.2.1 z.2.2 g))) * 1 *
      (sp (out2 v aenv (s14LabelL v z.2.1 z.2.2 f)) *
        star (sp (out2 v aenv (s14LabelL v z.2.1 z.2.2 g)))) *
      (1 / 2 : ℂ) ^ (v "f" + 1))
    (fun z : R14 v ↦ c14L v table z.1 z.2 f g *
      (uns (s14LabelL v z.1 z.2 f) * star (uns (s14LabelL v z.1 z.2 g))))
    q

/-- The statement-15 label of a reading on any label. -/
noncomputable def s15LabelL (v : String → Nat) (aenv : ArrEnv) (q : R15 v) (f : Nat → Bool) :
    Nat → Bool :=
  Sum.elim
    (fun z : Fin (2 ^ (v "f" + 1)) × R14 v ↦ HoareXReadoutInstrument.branch (v "accBase") 3
      (rec2 v) (v "f" + 1) z.1.val (out2 v aenv (s14LabelL v z.2.1 z.2.2 f)))
    (fun z : R14 v ↦ s14LabelL v z.1 z.2 f) q

section terms
variable (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
  (m2 : Fin (2 ^ (v "f" + 1))) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1))
  (i j : Fin (2 ^ v "dim"))

theorem s14Vented_eq :
    s14Vented v aenv table S a lab (r, m, i, j) =
      c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c14L v table r m (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  simp only [s14Vented, c14L, kL, initSign, s14g_eq]
  ring

theorem s15Vented_inl :
    s15Vented v aenv table S a lab (Sum.inl (m2, (r, m, i, j))) =
      c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c15L v aenv table (Sum.inl (m2, (r, m))) (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  have assoc (p q x y z : ℂ) : p * q * x * 1 * y * z = p * (q * x * 1 * y * z) := by ring
  refine Eq.trans ?_ (assoc _ _ _ _ _)
  exact congrArg (· * _ * 1 * _ * _) (s14Vented_eq v aenv table S a lab r m i j)

theorem s15Vented_inr :
    s15Vented v aenv table S a lab (Sum.inr (r, m, i, j)) =
      c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab) i j *
        c15L v aenv table (Sum.inr (r, m)) (labelOf (v "dim") i) (labelOf (v "dim") j) := by
  refine Eq.trans ?_ (mul_assoc _ _ _)
  exact congrArg (· * _) (s14Vented_eq v aenv table S a lab r m i j)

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
        c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
          (superOf (v "dim") S a lab) i j •
        (c15L v aenv table q (labelOf (v "dim") i) (labelOf (v "dim") j) •
          outerOf (v "dim") (U (s15LabelL v aenv q (labelOf (v "dim") i)))
            (U (s15LabelL v aenv q (labelOf (v "dim") j)))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, s15Vented_inl, s15Vented_inr,
    s15Label_inl_f, s15Label_inl_g, s15Label_inr_f, s15Label_inr_g, smul_smul]

/-- An admitted statement-4 input label: its lookup and subtraction output meets the extended
cells. -/
theorem lsLabel_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    (f : Nat → Bool) (hpp : ∀ k < 2 ^ (v "w4"), f (v "ppBase" + k) = false)
    (hrec : ∀ k < lk v, f (v "cb" + k) = false) (hin : mxSubInput v table f)
    (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, f p.1 = p.2) :
    Meets (extCells v) (lsLabel v aenv f) := by
  let lv := HoareLoop4LookupContract.values v
  let Lk := HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    omega
  have hl := HoareLoop4LookupContract.lookup_layout v h.guard
  have hpost := mx_lookup_post_input v h (arrAt aenv "Tanf") table f hpp hrec hin
  have hc : ∀ j, j ≤ v "f" - 1 + 1 → Lk (v "accBase" + 3 * j + 2) = false := fun j hj ↦ by
    simpa only [Nat.add_assoc] using! hpost.1 j (by omega)
  have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (v "w4") ≤ q)
      (hhi : v "accBase" + 3 * (v "f" + 2) ≤ q) : lsLabel v aenv f q = f q := by
    unfold lsLabel
    rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
    exact HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec q hq
      (by change q < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q; omega)
      (fun j hj ↦ by
        change j < v "f" + 1 at hj
        change q ≠ v "accBase" + 3 * j
        omega)
  have hcl' (p : Nat × Bool) (hp' : p ∈ recAB v ++ recFix v ++ laterCells v) : f p.1 = p.2 :=
    hcl p (by simp only [List.mem_append] at hp' ⊢; tauto)
  have hfitE := extCells_fit v h
  intro p hp'
  simp only [extCells, List.mem_append] at hp'
  rcases hp' with ((((hcz | hfl) | hab) | hfx) | (hlt | hpz))
  · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hcz
    simp only [Nat.zero_testBit]
    unfold lsLabel
    rw [show v "accBase" + 2 + 3 * k = v "accBase" + 3 * k + 2 by omega]
    exact final_carry _ _ _ hc k (by omega)
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    unfold lsLabel
    rw [final_rest _ _ _ hc _ (fun j hj ↦ by simp only [flag, ModAddBackRow.flagW]; omega)]
    have hfq : flag v < v "dim" := flagC_fit v h (flag v, false) (by simp [flagC])
    exact (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec _ hfq
      (by change flag v < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ flag v
          simp only [flag, ModAddBackRow.flagW]; omega)
      (fun j hj ↦ by
        change j < v "f" + 1 at hj
        change flag v ≠ v "accBase" + 3 * j
        simp only [flag, ModAddBackRow.flagW]; omega)).trans (hcl (flag v, false) (by simp [flagC]))
  · have hq := hfitE p (by simp only [extCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hab
    dsimp only at hq ⊢
    rw [keep _ hq (by omega) (by omega)]
    exact hcl' (nextBase v + k, false)
      (List.mem_append_left _ (List.mem_append_left _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
  · simp only [recFix, List.mem_singleton] at hfx
    subst hfx
    have hq : fixSlot v < v "dim" := recFix_fit v h (fixSlot v, false) (by simp [recFix])
    dsimp only at hq ⊢
    rw [keep _ hq (by unfold fixSlot; omega) (by unfold fixSlot; omega)]
    exact hcl' (fixSlot v, false) (by simp [recFix])
  · have hq := hfitE p (by simp only [extCells, List.mem_append]; tauto)
    have hgt := laterCells_gt v h p hlt
    rw [keep _ hq (by unfold fixSlot at hgt; omega) (by unfold fixSlot at hgt; omega)]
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

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
