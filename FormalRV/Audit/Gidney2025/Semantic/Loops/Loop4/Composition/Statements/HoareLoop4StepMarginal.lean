import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepSuffixStages

/-!
# Fourth-loop step after the copy as one retained marginal

This module carries the fourth-loop step after the copy as one retained marginal, through the parsed rows of
every callee. `suffixCmd` and `uncopyCmd` are the suffix and the uncopy, and `step_marginal` shows that the
statement-15 marginal passes the products, vents and releases, each pair gaining the vent phases of its
product labels, and then the uncopy.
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
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- Statements 16-21: products, vent loops and releases. -/
noncomputable def suffixCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (.useq (.useq (ppLCmd v) (ppHCmd v)) (.useq (phaseACmd v tb) (phaseBCmd v tb)))
    (.useq (relLCmd v) (relHCmd v))

/-- The uncopy. -/
noncomputable def uncopyCmd (v : String → Nat) : BaseCom (v "dim") := copyCmd v

theorem postCells_suffix (v : String → Nat) (f : Nat → Bool) (hf : Meets (postCells v) f) :
    Meets (suffixCells v) f :=
  fun p hp' ↦ hf p (by simp only [suffixCells, postCells, List.mem_append] at hp' ⊢; tauto)

/-- A second-readout branch of the second lookup's output of an admitted label keeps the
product band and release records clean. -/
theorem readout2_label_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (m : Nat)
    (f : Nat → Bool) (hf : Meets (postCells v) f) :
    Meets (suffixCells v) (HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v)
      (v "f" + 1) m (out2 v aenv f)) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hout := (lookup2_output_meets v h aenv f hf).2.2
  intro p hp'
  have hpos : (∀ k < v "f" + 1, p.1 ≠ v "accBase" + 3 * k) ∧
      ∀ k < v "f" + 1, p.1 ≠ rec2 v + k := by
    simp only [suffixCells, ppZ, recRelL, recRelH, List.mem_append, mem_zeroBandCells] at hp'
    unfold rec2
    rcases hp' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;> dsimp only <;>
      exact ⟨fun k hk ↦ by omega, fun k hk ↦ by omega⟩
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hpos.1 hpos.2]
  exact hout p hp'

#verify_clean postCells_suffix
#verify_clean readout2_label_meets

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "f" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
    (lookup2Cmd v aenv))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (cS : Ctx) (hvS : ∀ n, cS.lookupVar n = (v n : ℂ))
  (htS : ∀ j, cS.lookupArr "Tbar" j = (tb j : ℂ))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb hvS htS in
/-- Statements 2-17 of the fourth-loop step: the whole statement-15 marginal passes the
products, vents and releases, each pair gaining the vent phases of its product labels, then the
uncopy. -/
theorem step_marginal :
    let W := s15Weight v aenv table S a lab
    let Lf := s15Label v aenv (fun x ↦ s14Label v x x.2.2.1)
    let Lg := s15Label v aenv (fun x ↦ s14Label v x x.2.2.2)
    forgetRest (v "dim") (relRecs v ++ condRecs v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (relRecs v ++ condRecs v) (∑ y : S15I v,
        (W y * ventPhase v tb (productsLabel v (Lf y)) (productsLabel v (Lg y))) •
          outerOf (v "dim") (copyAct v (Lf y))
            (copyAct v (Lg y))) := by
  intro W Lf Lg
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  let s15 := c_eval (condCmd v aenv)
    (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))
  have h15 : forgetRest (v "dim") (condRecs v) s15 =
      forgetRest (v "dim") (condRecs v) (∑ y, W y • outerOf (v "dim") (Lf y) (Lg y)) :=
    cond_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean cAB
      hcAB hrAB callees lookupRow2 cmpRow mxRow2
  have hpos : s15.PosSemidef :=
    c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _))
  have hK : ∀ q ∈ condRecs v,
      nextBase v ≤ q ∧ q < mx2Base v := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
    rcases List.mem_append.mp hq with hq | hq
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
  have hmeet : ∀ y ∈ Finset.univ, W y ≠ 0 →
      Meets (suffixCells v) (Lf y) ∧ Meets (suffixCells v) (Lg y) := by
    intro y _ hW
    rcases y with ⟨m, x⟩ | x
    · have hwx : s14Weight v aenv table S a lab x ≠ 0 := fun hz ↦ hW (by
        simp only [W, s15Weight, Sum.elim_inl, hz, zero_mul])
      have hm := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
        x hwx
      exact ⟨readout2_label_meets v h aenv m.val _ hm.1,
        readout2_label_meets v h aenv m.val _ hm.2⟩
    · have hwx : s14Weight v aenv table S a lab x ≠ 0 := fun hz ↦ hW (by
        simp only [W, s15Weight, Sum.elim_inr, hz, zero_mul])
      have hm := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
        x hwx
      exact ⟨postCells_suffix v _ hm.1, postCells_suffix v _ hm.2⟩
  have h21 := suffix_stage F cS v h hvS tb htS (condRecs v) hK s15 hpos Finset.univ W Lf Lg
    hmeet h15
  have hK' : ∀ q ∈ relRecs v ++ condRecs v, v "cb" ≤ q ∧ q < v "dim" := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hq
      exact ⟨by omega, hq.1.1⟩
    · have := hK q hq
      have hend := recMx2_fit v h (mx2Base v, false)
        ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, rfl⟩)
      dsimp only at hend
      omega
  exact uncopy_stage v h (relRecs v ++ condRecs v) hK' _ Finset.univ
    (fun y ↦ W y * ventPhase v tb (productsLabel v (Lf y)) (productsLabel v (Lg y))) Lf Lg h21

end

#verify_clean step_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
