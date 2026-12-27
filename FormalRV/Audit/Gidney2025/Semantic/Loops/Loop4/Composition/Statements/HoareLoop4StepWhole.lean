import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepReadWeights

/-!
# Whole fourth-loop step on a coherent input family

This module proves the whole fourth-loop step on a coherent input family: with its record band `stepBand`
forgotten, the step is pure (`step_pure`, `step_whole`). Every input pair keeps its amplitude on labels
independent of the readings; the comparator's carry phase cancels the add-back readout's wrap phase reading by
reading.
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
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)
open HoareLoop4StepChannel (VentLaw)
open HoareUnloop3StepCells (forgetRest_outerOf_congr)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The step's whole record band. -/
def stepBand (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (v "cb") (stepSize v)

theorem mem_stepBand (v : String → Nat) (w : Nat) :
    w ∈ stepBand v ↔ v "cb" ≤ w ∧ w < v "cb" + stepSize v := by
  unfold stepBand
  rw [HoareAddNoCarryCoherent.mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro hw
    exact ⟨w - v "cb", by omega, by omega⟩

/-- An admitted input label's statement-15 sides agree on the step's record band. -/
theorem band_agree (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f g : Nat → Bool)
    (hppf : ∀ k < 2 ^ (v "w4"), f (v "ppBase" + k) = false)
    (hrecf : ∀ k < lk v, f (v "cb" + k) = false)
    (hinf : mxSubInput v (fun _ ↦ 0) f)
    (hclf : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, f p.1 = p.2)
    (hppg : ∀ k < 2 ^ (v "w4"), g (v "ppBase" + k) = false)
    (hrecg : ∀ k < lk v, g (v "cb" + k) = false)
    (hing : mxSubInput v (fun _ ↦ 0) g)
    (hclg : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, g p.1 = p.2)
    (w : Nat) (hw : w ∈ stepBand v) :
    copyAct v (s15LabelL v aenv q (lsLabel v aenv f)) w =
      copyAct v (s15LabelL v aenv q (lsLabel v aenv g)) w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have hbd := h.band_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  obtain ⟨hw1, hw2⟩ := (mem_stepBand v w).mp hw
  have hwd : w < v "dim" := by omega
  rw [copyAct_off v _ w (Or.inr (by omega)), copyAct_off v _ w (Or.inr (by omega))]
  have prep (u : Nat → Bool) (hpp : ∀ k < 2 ^ (v "w4"), u (v "ppBase" + k) = false)
      (hrec : ∀ k < lk v, u (v "cb" + k) = false) (hin : mxSubInput v (fun _ ↦ 0) u)
      (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, u p.1 = p.2) :
      Meets (extCells v) (lsLabel v aenv u) ∧
        (∀ x, x < v "dim" → v "ppBase" + 2 ^ (v "w4") ≤ x →
          v "accBase" + 3 * (v "f" + 1) ≤ x → lsLabel v aenv u x = u x) :=
    ⟨lsLabel_meets v h aenv (fun _ ↦ 0) u hpp hrec hin hcl,
      fun x hx hlo hhi ↦ lsLabel_keep v h aenv u hpp hrec hin.1 x hx (Or.inr hlo) hhi⟩
  obtain ⟨mf, kf⟩ := prep f hppf hrecf hinf hclf
  obtain ⟨mg, kg⟩ := prep g hppg hrecg hing hclg
  by_cases hR : w ∈ relRecs v ++ condRecs v
  · rw [s15LabelL_R v h aenv q _ mf w hR, s15LabelL_R v h aenv q _ mg w hR]
  by_cases hls : w < recordBase v + v "f"
  · rw [s15LabelL_rs v h aenv q _ mf w ⟨hw1, hls⟩ hwd,
      s15LabelL_rs v h aenv q _ mg w ⟨hw1, hls⟩ hwd,
      kf w hwd (by omega) (by omega), kg w hwd (by omega) (by omega)]
    by_cases hl : w < recordBase v
    · obtain ⟨k, hk, rfl⟩ : ∃ k < lk v, w = v "cb" + k := ⟨w - v "cb", by omega, by omega⟩
      rw [hrecf k hk, hrecg k hk]
    · obtain ⟨k, hk, rfl⟩ : ∃ k < v "f", w = recordBase v + k :=
        ⟨w - recordBase v, by omega, by omega⟩
      rw [hinf.2.1 k hk, hing.2.1 k hk]
  have notR (lo n : Nat) (hsub : ∀ k < n, lo + k ∈ relRecs v ++ condRecs v)
      (hlo : lo ≤ w) (hn : w < lo + n) : False :=
    hR (by obtain ⟨k, hk, rfl⟩ : ∃ k < n, w = lo + k := ⟨w - lo, by omega, by omega⟩
           exact hsub k hk)
  have inCond (lo n : Nat) (hl : HoareAddNoCarryCoherent.recs lo n = cmpRecs v ∨
      HoareAddNoCarryCoherent.recs lo n =
        HoareAddNoCarryCoherent.recs (tailBase v) (lk v) ∨
      HoareAddNoCarryCoherent.recs lo n =
        HoareAddNoCarryCoherent.recs (nextBase v) (v "f")) :
      ∀ k < n, lo + k ∈ relRecs v ++ condRecs v := by
    intro k hk
    have hm : lo + k ∈ HoareAddNoCarryCoherent.recs lo n :=
      (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr ⟨k, hk, rfl⟩
    apply List.mem_append_right
    unfold condRecs
    rcases hl with hl | hl | hl <;> rw [hl] at hm <;> simp only [List.mem_append] <;> tauto
  have hnotAB : ¬ (nextBase v ≤ w ∧ w < fixSlot v) :=
    fun hc ↦ notR _ _ (inCond (nextBase v) (v "f") (Or.inr (Or.inr rfl)))
      hc.1 (by omega)
  have hnotL2 : ¬ (tailBase v ≤ w ∧ w < cmpBase v) :=
    fun hc ↦ notR _ _ (inCond (tailBase v) (lk v) (Or.inr (Or.inl rfl)))
      hc.1 (by omega)
  have hnotCmp : ¬ (cmpBase v ≤ w ∧ w < mx2Base v) :=
    fun hc ↦ notR _ _ (inCond (cmpBase v) (v "f" + 1) (Or.inl rfl))
      hc.1 (by omega)
  have hnotRel : ¬ (relBase v ≤ w) := by
    intro hc
    apply hR
    apply List.mem_append_left
    simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    omega
  have side (u : Nat → Bool) (hu : Meets (extCells v) (lsLabel v aenv u))
      (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :
      s14LabelL v r m (lsLabel v aenv u) w =
        if w < nextBase v then r.val.testBit (w - (recordBase v + v "f"))
        else if w = fixSlot v then m.val.testBit 0 else false := by
    by_cases h1 : w < nextBase v
    · rw [ite_eq_left h1]
      obtain ⟨k, hk, rfl⟩ : ∃ k < v "f" + 1, w = recordBase v + v "f" + k :=
        ⟨w - (recordBase v + v "f"), by omega, by omega⟩
      rw [show recordBase v + v "f" + k - (recordBase v + v "f") = k by omega]
      exact addback_readout_record v h _ _ _ _ k hk
    rw [ite_eq_right h1]
    by_cases h2 : w = fixSlot v
    · rw [ite_eq_left h2, h2]
      exact (addback_flag_cells v h _ r.val _ m.val).1
    rw [ite_eq_right h2]
    obtain ⟨k, hk, hwk⟩ : ∃ k < v "f" + 1, w = mx2Base v + k :=
      ⟨w - (mx2Base v), by omega, by omega⟩
    subst hwk
    exact s14_transfer v h r m _ hu (mx2Base v + k, false) (by
      have hm : (mx2Base v + k, false) ∈ recMx2 v :=
        (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
      simp only [postCells, List.mem_append]
      tauto)
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
        (out2 v aenv (s14LabelL v r m (lsLabel v aenv f))) w =
      HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
        (out2 v aenv (s14LabelL v r m (lsLabel v aenv g))) w
    by_cases hr2 : ∃ k < v "f" + 1, w = rec2 v + k
    · obtain ⟨k, hk, rfl⟩ := hr2
      rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk,
        HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk]
    have hr2' : ∀ k < v "f" + 1, w ≠ rec2 v + k := fun k hk he ↦ hr2 ⟨k, hk, he⟩
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) hr2',
      HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) hr2',
      out2_off v h aenv _ (s14_transfer v h r m _ mf) w hwd (Or.inl (by omega))
        (fun j hj ↦ by omega),
      out2_off v h aenv _ (s14_transfer v h r m _ mg) w hwd (Or.inl (by omega))
        (fun j hj ↦ by omega),
      side f mf r m, side g mg r m]
  · show s14LabelL v r m (lsLabel v aenv f) w = s14LabelL v r m (lsLabel v aenv g) w
    rw [side f mf r m, side g mg r m]

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
  (hin : ∀ x ∈ S, mxSubInput v (fun _ ↦ 0) (lab x))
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
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (v "w4")))
  (sTab : Nat → Nat)
  (hfirst : ∀ addr < 2 ^ (v "w4"),
    anf1 v aenv addr = (2 ^ (v "f" + 1) - sTab addr) % 2 ^ (v "f" + 1))
  (hsecond : ∀ addr < 2 ^ (v "w4"),
    table2 v aenv addr = 2 ^ (v "f" + 1) - (v "trunc" - sTab addr))
  (hs : ∀ addr < 2 ^ (v "w4"), sTab addr < v "trunc")
  (hacc : ∀ x ∈ S, accW v (lab x) < v "trunc")

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb hvS htS hA hB hfirst hsecond hs hacc in
/-- The fourth-loop step after the copy with its whole record band forgotten: the readings sum
out and every input pair keeps its amplitude, on labels independent of the readings. -/
theorem step_pure (q0 : R15 v) :
    let D := fun x ↦ copyAct v (s15LabelL v aenv q0 (lsLabel v aenv (lab x)))
    forgetRest (v "dim") (stepBand v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (stepBand v) (∑ x ∈ S, ∑ x' ∈ S,
        (a x * star (a x')) • outerOf (v "dim") (D x) (D x')) := by
  intro D
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have hbd := h.band_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  let B := stepBand v
  let K := (relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v)
  have hBd : ∀ w ∈ B, w < v "dim" := fun w hw ↦ by
    have := (mem_stepBand v w).mp hw; omega
  have hKB : ∀ w ∈ K, w ∈ B := by
    intro w hw
    apply (mem_stepBand v w).mpr
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      all_goals
        obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
    · have := mem_lsRecs v w hw
      omega
  have hKd : ∀ w ∈ K, w < v "dim" := fun w hw ↦ hBd w (hKB w hw)
  have hfam := step_family F c v h hv aenv ht S a lab (fun _ ↦ 0) hpp hrec hin lookupRow subRow
    clean cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb cS hvS htS hA hB
  dsimp only at hfam
  have hcl (y : ι) (hy : y ∈ S) :
      ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, lab y p.1 = p.2 :=
    fun p hp' ↦ clean y hy p (by simp only [List.mem_append] at hp' ⊢; tauto)
  have lin {τ : Type} (T : Finset τ) (X : τ → DensityMat (v "dim")) :
      forgetRest (v "dim") B (∑ t ∈ T, X t) = ∑ t ∈ T, forgetRest (v "dim") B (X t) :=
    c_eval_finset_sum _ _ _
  rw [← FormalRV.QParamSpec.Hoare.forgetRest_absorb_subset (v "dim") K B hKB hKd, hfam,
    FormalRV.QParamSpec.Hoare.forgetRest_absorb_subset (v "dim") K B hKB hKd]
  have hterm (q : R15 v) (x x' : ι) (hx : x ∈ S) (hx' : x' ∈ S) :
      forgetRest (v "dim") B (outerOf (v "dim")
        (copyAct v (s15LabelL v aenv q (lsLabel v aenv (lab x))))
        (copyAct v (s15LabelL v aenv q (lsLabel v aenv (lab x'))))) =
      forgetRest (v "dim") B (outerOf (v "dim") (D x) (D x')) := by
    have mx := lsLabel_meets v h aenv (fun _ ↦ 0) (lab x) (hpp x hx) (hrec x hx) (hin x hx)
      (hcl x hx)
    have mx' := lsLabel_meets v h aenv (fun _ ↦ 0) (lab x') (hpp x' hx') (hrec x' hx')
      (hin x' hx') (hcl x' hx')
    have offB (u : Nat → Bool) (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
        (hwB : w ∉ B) : copyAct v (s15LabelL v aenv q u) w =
          copyAct v (s15LabelL v aenv q0 u) w := by
      have hout (w' : Nat) (hw' : w' < v "dim") (hwB' : w' ∉ B) :
          s15LabelL v aenv q u w' = s15LabelL v aenv q0 u w' :=
        s15LabelL_offB v h aenv q q0 u hu w' hw' (by
          by_contra hc
          push Not at hc
          exact hwB' ((mem_stepBand v w').mpr hc))
      by_cases hc : w < v "cb"
      · exact copyAct_congr v h _ _ (fun w' hw' ↦ hout w' (by omega)
          (fun hm ↦ by have := (mem_stepBand v w').mp hm; omega)) w hc
      · rw [copyAct_off v _ w (Or.inr (by omega)), copyAct_off v _ w (Or.inr (by omega))]
        exact hout w hw hwB
    apply forgetRest_outerOf_congr B hBd
    · exact fun w hw hwB ↦ offB _ mx w hw hwB
    · exact fun w hw hwB ↦ offB _ mx' w hw hwB
    · exact fun w hw ↦ band_agree v h aenv q (lab x) (lab x') (hpp x hx) (hrec x hx) (hin x hx)
        (hcl x hx) (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') w hw
    · exact fun w hw ↦ band_agree v h aenv q0 (lab x) (lab x') (hpp x hx) (hrec x hx)
        (hin x hx) (hcl x hx) (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') w hw
  rw [lin, lin]
  simp only [lin, forgetRest_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' hx' ↦ ?_)
  have hc (q : R15 v) := c15L_family v h aenv sTab hfirst hsecond h.trunc_le hs q (lab x)
    (lab x') (hpp x hx) (hrec x hx) (hin x hx) (hcl x hx) (hacc x hx)
    (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') (hacc x' hx')
  simp only [hc, fun q ↦ hterm q x x' hx hx']
  rw [← Finset.sum_smul, ← Finset.mul_sum, readW_sum, mul_one]

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb hvS htS hA hB hfirst hsecond hs hacc in
/-- The whole fourth-loop step on an input family `lab0` whose copied labels are `lab`: with
the record band forgotten, the step is pure. -/
theorem step_whole (lab0 : ι → Nat → Bool)
    (hcopy : ∀ x ∈ S, lab x = copyAct v (lab0 x)) (q0 : R15 v) :
    let D := fun x ↦ copyAct v (s15LabelL v aenv q0 (lsLabel v aenv (lab x)))
    forgetRest (v "dim") (stepBand v)
        (c_eval (HoareLoop4StepLowering.command v aenv tb) (superOf (v "dim") S a lab0)) =
      forgetRest (v "dim") (stepBand v) (∑ x ∈ S, ∑ x' ∈ S,
        (a x * star (a x')) • outerOf (v "dim") (D x) (D x')) := by
  intro D
  have hcp := HoareLoop4StepChannel.copy_step v h S a lab0
  have hlab : superOf (v "dim") S a (fun x ↦ copyAct v (lab0 x)) = superOf (v "dim") S a lab := by
    apply HoareCascadeConsume.superOf_congr_on
    intro x hx q _
    rw [hcopy x hx]
  have hstep : c_eval (HoareLoop4StepLowering.command v aenv tb) (superOf (v "dim") S a lab0) =
      c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))) := by
    show c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
      (c_eval (step14Cmd v aenv) (c_eval (copyCmd v) (superOf (v "dim") S a lab0))))) = _
    rw [show c_eval (copyCmd v) (superOf (v "dim") S a lab0) =
      superOf (v "dim") S a (fun x ↦ copyAct v (lab0 x)) from hcp, hlab]
  rw [hstep]
  exact step_pure F c v h hv aenv ht S a lab hpp hrec hin lookupRow subRow clean cAB hcAB hrAB
    callees lookupRow2 cmpRow mxRow2 tb htb cS hvS htS hA hB sTab hfirst hsecond hs hacc q0

end

#verify_clean mem_stepBand
#verify_clean band_agree
#verify_clean step_pure
#verify_clean step_whole

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
