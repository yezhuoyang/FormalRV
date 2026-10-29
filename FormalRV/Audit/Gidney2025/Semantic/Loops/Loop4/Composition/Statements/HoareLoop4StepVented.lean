import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepInputFamily

/-!
# Fourth-loop step with both vents applied

This module shows that, with both vents applied, every lookup-table readout sign of the fourth-loop step
cancels (`step_vented`). `s15Weight_split` splits the statement-15 weight into its table signs, and
`tableSign_mul_self` shows that a table sign squares to one.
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
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor addAct_congr
  forgetRest_outerOf_congr forgetRest_outerOf_zero branch_congr recordProj
  forgetLin cascade_congr)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The statement-15 weight carries the first-table signs of its statement-14 pair and, on the
selected reading, the second readout's pair signs. -/
theorem s15Weight_split (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (y : S15I v) :
    let x := y.elim Prod.snd id
    let T := fun i : Fin (2 ^ v "dim") ↦
      tableSign v (arrAt aenv "Tanf") (v "tOff") x.1.val (labelOf (v "dim") i)
    let sg := fun u : Nat → Bool ↦ y.elim (fun z ↦ ReadoutGraphCaller.pairSign
      (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
      (fun q ↦ table2 v aenv (Loop4FirstReadoutGraph.address v q)) z.1 u) (fun _ ↦ 1)
    s15Weight v aenv table S a lab y = s15Vented v aenv table S a lab y *
      (T x.2.2.1 * star (T x.2.2.2) * (sg (out2 v aenv (s14Label v x x.2.2.1)) *
        star (sg (out2 v aenv (s14Label v x x.2.2.2))))) := by
  rcases y with ⟨m2, z⟩ | z
  · intro x T sg
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    simp only [s15Weight, s15Vented, Sum.elim_inl, sg, x, T]
    rw [hs]
    ring
  · intro x T sg
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    simp only [s15Weight, s15Vented, Sum.elim_inr, sg, x, T, star_one, mul_one, id_eq]
    rw [hs]
    ring

/-- A table sign squares to one. -/
theorem tableSign_mul_self (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : tableSign v tanf cube m w * tableSign v tanf cube m w = 1 :=
  sign_mul_self _ _ _

theorem tableSign_star (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : star (tableSign v tanf cube m w) = tableSign v tanf cube m w := by
  unfold tableSign
  rw [sign_eq_prod, star_prod]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  split_ifs <;> simp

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
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (v "w4")))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb cS hvS htS hA hB in
/-- The fourth-loop step after the copy with both vents applied: under the table laws, every
lookup-table readout sign cancels, leaving the vented weights. -/
theorem step_vented :
    forgetRest (v "dim") (relRecs v ++ condRecs v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (relRecs v ++ condRecs v) (∑ y : S15I v,
        s15Vented v aenv table S a lab y •
          outerOf (v "dim")
            (copyAct v
              (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y))
            (copyAct v
              (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y))) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hm := step_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
    cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb cS hvS htS
  dsimp only at hm
  rw [hm]
  congr 1
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  congr 1
  have hsplit := s15Weight_split v h aenv table S a lab y
  dsimp only at hsplit
  rw [hsplit]
  have hunit (cube m : Nat) (i : Fin (2 ^ v "dim")) :
      tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i) *
        tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i) = 1 :=
    tableSign_mul_self _ _ _ _ _
  have hstar (cube m : Nat) (w : Nat → Bool) :
      star (tableSign v (arrAt aenv "Tanf") cube m w) = tableSign v (arrAt aenv "Tanf") cube m w :=
    tableSign_star _ _ _ _ _
  have hz14 (z : S14I v) (hw : s14Weight v aenv table S a lab z = 0) :
      s14Vented v aenv table S a lab z = 0 := by
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    rw [hw, hstar] at hs
    have h1 := hunit (v "tOff") z.1.val z.2.2.1
    have h2 := hunit (v "tOff") z.1.val z.2.2.2
    rcases mul_eq_zero.mp hs.symm with h0 | h0
    · exact h0
    · exfalso
      rcases mul_eq_zero.mp h0 with h4 | h4
      · rw [h4] at h1
        simp at h1
      · rw [h4] at h2
        simp at h2
  have hadr (z : S14I v) (i : Fin (2 ^ v "dim")) (hmi : Meets (postCells v) (s14Label v z i)) :
      ewWord (v "addrBase") (v "w4") (out2 v aenv (s14Label v z i)) =
        ewWord (v "addrBase") (v "w4") (labelOf (v "dim") i) := by
    refine (bitWord_congr _ _ _ (fun t ht ↦ ?_)).trans (s14Label_addr v h z i)
    exact out2_off v h aenv _ hmi _ (by omega) (Or.inr (by omega)) (fun j _ ↦ by omega)
  rcases y with ⟨m2, z⟩ | z
  · by_cases hw : s14Weight v aenv table S a lab z = 0
    · have hv0 : s15Vented v aenv table S a lab (Sum.inl (m2, z)) = 0 := by
        simp only [s15Vented, Sum.elim_inl, hz14 z hw, zero_mul]
      rw [hv0]
      ring
    have hmf := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean z hw
    have hvent := s15_vents v h aenv tb hA hB (Sum.inl (m2, z)) hmf.1 hmf.2
    simp only [Sum.elim_inl, id_eq] at hvent
    rw [hvent]
    simp only [Sum.elim_inl, id_eq, mx2_sign v h aenv]
    rw [tableSign_congr v _ _ _ _ _ (hadr z _ hmf.1),
      tableSign_congr v _ _ _ _ _ (hadr z _ hmf.2)]
    simp only [star_mul', hstar]
    set t1 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.1)
    set t2 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.2)
    set t3 := tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (v "w4")) m2.val
      (labelOf (v "dim") z.2.2.1)
    set t4 := tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (v "w4")) m2.val
      (labelOf (v "dim") z.2.2.2)
    set V := s15Vented v aenv table S a lab (Sum.inl (m2, z))
    have e1 : t1 * t1 = 1 := hunit _ _ _
    have e2 : t2 * t2 = 1 := hunit _ _ _
    have e3 : t3 * t3 = 1 := hunit _ _ _
    have e4 : t4 * t4 = 1 := hunit _ _ _
    linear_combination (V * (t2 * t2) * (t3 * t3) * (t4 * t4)) * e1 +
      (V * (t3 * t3) * (t4 * t4)) * e2 + (V * (t4 * t4)) * e3 + V * e4
  · by_cases hw : s14Weight v aenv table S a lab z = 0
    · have hv0 : s15Vented v aenv table S a lab (Sum.inr z) = 0 := by
        simp only [s15Vented, Sum.elim_inr, hz14 z hw, zero_mul]
      rw [hv0]
      ring
    have hmf := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean z hw
    have hvent := s15_vents v h aenv tb hA hB (Sum.inr z) hmf.1 hmf.2
    simp only [Sum.elim_inr, id_eq] at hvent
    rw [hvent]
    have h0 (i : Fin (2 ^ v "dim")) :
        tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (v "w4")) 0 (labelOf (v "dim") i) =
          1 := sign_zero _ _
    simp only [Sum.elim_inr, id_eq, h0, star_one, mul_one, star_mul', hstar]
    set t1 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.1)
    set t2 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.2)
    set V := s15Vented v aenv table S a lab (Sum.inr z)
    have e1 : t1 * t1 = 1 := hunit _ _ _
    have e2 : t2 * t2 = 1 := hunit _ _ _
    linear_combination (V * (t2 * t2)) * e1 + V * e2

end

#verify_clean s15Weight_split
#verify_clean tableSign_mul_self
#verify_clean tableSign_star
#verify_clean step_vented

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
