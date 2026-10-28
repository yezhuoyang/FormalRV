import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepSecondLookup

/-!
# Fourth-loop step: conditional arm on the flag record

This module carries the fourth-loop step's conditional arm on the flag record. The selected reading runs the
parsed second lookup, comparator and second readout; the unselected reading is the identity. Both are carried
as one retained marginal through statement 15. `s15Label` and `s15Weight` are the marginal's labels and
weights, `cond_after_addback` treats each outcome of the second readout, and `cond_marginal` gives the
statement as one retained marginal.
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
open HoareUnloop3StepCells (recordProj branch_outerOf)
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets Supported)
open scoped BigOperators ComplexOrder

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
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "f" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))

include h hv ht hpp hrec hin lookupRow subRow hcAB hrAB callees in
/-- The actual fourth-loop step through its flag readout, as a retained pair sum at the add-back
record band. -/
theorem flag_marginal
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++
      recSub v, lab x p.1 = p.2) :
    forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (nextBase v) (v "f"))
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (nextBase v) (v "f"))
        (∑ x : S14I v, s14Weight v aenv table S a lab x •
          outerOf (v "dim") (s14Label v x x.2.2.1) (s14Label v x x.2.2.2)) := by
  let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
  have hrow := addback_after_lookup_readout F c v h hv aenv ht S a lab table hpp hrec hin
    lookupRow subRow clean cAB hcAB hrAB callees rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - (nextBase v), by omega, by omega⟩)
  have hflag : forgetRest (v "dim") rs (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      ∑ x : S14I v, s14Coeff v aenv table S a lab x • forgetRest (v "dim") rs
        (outerOf (v "dim") (s14Label v x x.2.2.1) (s14Label v x x.2.2.2)) := by
    simpa only [S14I, s14Coeff, s14Label, s14g, Fintype.sum_prod_type,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf,
      FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul, mul_assoc] using hrow
  rw [hflag]
  unfold forgetRest
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [c_eval_smul]
  rfl

include h hv ht hpp hrec hin lookupRow subRow hcAB hrAB callees in
/-- The actual reverse step through the selected reading of its conditional arm, up to the
second readout: statements 3-14, the parent's record projection, the second lookup and the
comparison block, as a retained pair sum admitted to the second readout. -/
theorem compare_after_addback
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
      recSub v, lab x p.1 = p.2)
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
      (lookup2Cmd v aenv))
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v))) :
    let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
    let R2 := HoareAddNoCarryCoherent.recs (tailBase v) (lk v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
    let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
    let w3 := fun x : S14I v ↦
      w x * (sel (Fl x) * star (sel (Gl x))) * 1 * (sp (out (Fl x)) * star (sp (out (Gl x))))
    let sigma3 := c_eval (cmpCmd v)
      (c_eval (lookup2Cmd v aenv)
        (recordProj (v "dim") (fixSlot v) true
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) sigma3 =
        forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
          (∑ x : S14I v, w3 x • outerOf (v "dim") (out (Fl x)) (out (Gl x))) ∧
      Supported (ReadoutAdm v (table2 v aenv)) sigma3 ∧
      ∀ x : S14I v, w3 x ≠ 0 →
        ReadoutAdm v (table2 v aenv) (out (Fl x)) ∧ ReadoutAdm v (table2 v aenv) (out (Gl x)) := by
  intro rs R2 w Fl Gl out sel sp w3 sigma3
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hrsb : ∀ q ∈ rs, nextBase v ≤ q ∧ q < recordBase v + 3 * v "f" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hR2b : ∀ q ∈ R2, tailBase v ≤ q ∧
      q < tailBase v + lk v := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hcmpb : ∀ q ∈ cmpRecs v, cmpBase v ≤ q ∧
      q < cmpBase v + (v "f" + 1) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let sigma := c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [List.mem_append] at hp' ⊢
      tauto))
  have hmeetP (x : S14I v) (hw : w x ≠ 0) :
      Meets (postCells v) (Fl x) ∧ Meets (postCells v) (Gl x) :=
    flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean x hw
  have sub (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p ∈ postCells v) (u : Nat → Bool)
      (hu : Meets (postCells v) u) : Meets L u := fun p hp' ↦ hu p (hL p hp')
  have st1 := cond_lookup_branch F c v h aenv ht lookupRow2 rs
    (fun q hq ↦ by have := hrsb q hq; omega) sigma hpos Finset.univ w Fl Gl
    (fun x _ hw ↦ ⟨sub _ (fun p hp' ↦ by simp only [postCells, List.mem_append] at hp' ⊢; tauto)
        _ (hmeetP x hw).1,
      sub _ (fun p hp' ↦ by simp only [postCells, List.mem_append] at hp' ⊢; tauto)
        _ (hmeetP x hw).2⟩) hM
  let sigma2 := c_eval (lookup2Cmd v aenv) (recordProj (v "dim") (fixSlot v) true sigma)
  have hpos2 : sigma2.PosSemidef :=
    c_eval_psd_preserving _ _ (hpos.mul_mul_conjTranspose_same _)
  let w2 := fun x : S14I v ↦ w x * (sel (Fl x) * star (sel (Gl x))) * 1
  have hw2 (x : S14I v) (hz : w2 x ≠ 0) : w x ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have st2 := cond_compare_stage F c v h cmpRow (R2 ++ rs)
    (fun q hq ↦ by
      rcases List.mem_append.mp hq with hq | hq
      · have := hR2b q hq; omega
      · have := hrsb q hq; omega)
    sigma2 hpos2 Finset.univ w2 (fun x ↦ out (Fl x)) (fun x ↦ out (Gl x))
    (fun x _ hz ↦ ⟨(lookup2_output_meets v h aenv _ (hmeetP x (hw2 x hz)).1).1,
      (lookup2_output_meets v h aenv _ (hmeetP x (hw2 x hz)).2).1⟩) st1
  have hpos3 : sigma3.PosSemidef := c_eval_psd_preserving _ _ hpos2
  have hw3 (x : S14I v) (hz : w3 x ≠ 0) : w x ≠ 0 := hw2 x (left_ne_zero_of_mul hz)
  have hK : ∀ q ∈ cmpRecs v ++ (R2 ++ rs), v "cb" ≤ q ∧ q < rec2 v := by
    intro q hq
    unfold rec2
    rcases List.mem_append.mp hq with hq | hq
    · have := hcmpb q hq; omega
    rcases List.mem_append.mp hq with hq | hq
    · have := hR2b q hq; omega
    · have := hrsb q hq; omega
  have hmeet3 : ∀ x ∈ (Finset.univ : Finset (S14I v)), w3 x ≠ 0 →
      ReadoutAdm v (table2 v aenv) (out (Fl x)) ∧ ReadoutAdm v (table2 v aenv) (out (Gl x)) :=
    fun x _ hz ↦ ⟨(lookup2_output_meets v h aenv _ (hmeetP x (hw3 x hz)).1).2.1,
      (lookup2_output_meets v h aenv _ (hmeetP x (hw3 x hz)).2).2.1⟩
  have hsupp3 := supported_readout v h (table2 v aenv) (cmpRecs v ++ (R2 ++ rs)) hK sigma3
    hpos3
    Finset.univ w3 (fun x ↦ out (Fl x)) (fun x ↦ out (Gl x)) st2 hmeet3
  exact ⟨st2, hsupp3, fun x hz ↦ hmeet3 x (Finset.mem_univ _) hz⟩

include h hv ht hpp hrec hin lookupRow subRow hcAB hrAB callees in
/-- The actual reverse step through the selected reading of its conditional arm: statements
3-14, the parent's record projection, the second lookup, the comparison block and one
outcome of the second readout, each through its parsed row. -/
theorem readout2_after_addback
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
      recSub v, lab x p.1 = p.2)
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
      (lookup2Cmd v aenv))
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
    (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (m2 : Fin (2 ^ (v "f" + 1))) :
    let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
    let R2 := HoareAddNoCarryCoherent.recs (tailBase v) (lk v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
    let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
    let sgn := ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues
      (mxVal v (rec2 v))) (fun z ↦ table2 v aenv (Loop4FirstReadoutGraph.address v z)) m2
    let rd := HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
        (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m2
          (c_eval (mx2Cmd v) (c_eval (cmpCmd v)
            (c_eval (lookup2Cmd v aenv)
              (recordProj (v "dim") (fixSlot v) true
                (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))))) =
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1 * (sp (out (Fl x)) * star (sp (out (Gl x)))) *
          ((1 / 2 : ℂ) ^ (v "f" + 1) * (sgn (out (Fl x)) * star (sgn (out (Gl x)))))) •
          outerOf (v "dim") (rd (out (Fl x))) (rd (out (Gl x)))) := by
  intro rs R2 w Fl Gl out sel sp sgn rd
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  obtain ⟨st2, hsupp3, hmeet3⟩ := compare_after_addback F c v h hv aenv ht S a lab table hpp hrec
    hin lookupRow subRow cAB hcAB hrAB callees clean lookupRow2 cmpRow
  have hK : ∀ q ∈ cmpRecs v ++ (R2 ++ rs), v "cb" ≤ q ∧ q < rec2 v := by
    intro q hq
    unfold rec2
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
    rcases List.mem_append.mp hq with hq | hq
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
  exact cond_readout_stage F c v h (table2 v aenv) mxRow2 (cmpRecs v ++ (R2 ++ rs)) hK _ hsupp3
    Finset.univ _ (fun x ↦ out (Fl x)) (fun x ↦ out (Gl x)) (fun x _ hz ↦ hmeet3 x hz) st2 m2

end

#verify_clean flag_marginal
#verify_clean compare_after_addback
#verify_clean readout2_after_addback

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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf proj_outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareUnloop3StepCells (recordProj branch_outerOf)
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported marginal_stage satCells_of_marginal
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- One outcome of the second readout after the unselected reading, as a linear map. -/
noncomputable def unselectedLin (v : String → Nat) (m : Fin (2 ^ (v "f" + 1))) :
    DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") where
  toFun rho := RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
    (recordProj (v "dim") (fixSlot v) false rho)
  map_add' x y := by
    simp only [map_add, RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
  map_smul' k x := by
    simp only [map_smul, RecordPartition.branch_smul, RingHom.id_apply]

/-- The admission cells after statement 14 fit the register. -/
theorem postCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ postCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app
    (rail0_fit v h 0) (carryZ_fit v h)) (flagC_fit v h)) (ppZ_fit v h)) (recL2_fit v h))
    (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)

/-- The admission cells after statement 14 avoid its forgotten add-back records. -/
theorem postCells_rs (v : String → Nat) (h : Layout v) : ∀ p ∈ postCells v,
    ∀ q ∈ HoareAddNoCarryCoherent.recs (nextBase v) (v "f"), p.1 ≠ q := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  intro p hp' q hq
  obtain ⟨j, hj, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
  simp only [postCells, rail0, carryZ, flagC, flag, ModAddBackRow.flagW, ppZ, recL2, recCmp,
    recMx2, recRelL, recRelH, List.mem_append, mem_wordCells, mem_zeroBandCells,
    List.mem_singleton] at hp'
  rcases hp' with (((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
    dsimp only <;> omega

/-- The records forgotten through statement 15. -/
def condRecs (v : String → Nat) : List Nat :=
  cmpRecs v ++ (HoareAddNoCarryCoherent.recs (tailBase v) (lk v) ++
    HoareAddNoCarryCoherent.recs (nextBase v) (v "f"))

/-- The statement-15 marginal's index: a second-readout outcome with a statement-14 pair on the
selected reading, or a statement-14 pair on the unselected reading. -/
abbrev S15I (v : String → Nat) : Type := (Fin (2 ^ (v "f" + 1)) × S14I v) ⊕ S14I v

/-- One side's label of the statement-15 marginal. -/
noncomputable def s15Label (v : String → Nat) (aenv : ArrEnv) (pick : S14I v → Nat → Bool) :
    S15I v → Nat → Bool :=
  Sum.elim (fun y ↦ HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1)
    y.1.val (out2 v aenv (pick y.2))) pick

/-- The statement-15 marginal's weight: the selected reading's projection, comparison
and readout factors, or the unselected reading's projection factor. -/
noncomputable def s15Weight (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat) {ι : Type}
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) : S15I v → ℂ :=
  let w := s14Weight v aenv table S a lab
  let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
  let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
  let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
  let uns := fun f : Nat → Bool ↦ if f (fixSlot v) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
  let sgn := fun m : Fin (2 ^ (v "f" + 1)) ↦ ReadoutGraphCaller.pairSign
    (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
    (fun z ↦ table2 v aenv (Loop4FirstReadoutGraph.address v z)) m
  Sum.elim
    (fun y ↦ w y.2 * (sel (Fl y.2) * star (sel (Gl y.2))) * 1 *
      (sp (out2 v aenv (Fl y.2)) * star (sp (out2 v aenv (Gl y.2)))) *
      ((1 / 2 : ℂ) ^ (v "f" + 1) *
        (sgn y.1 (out2 v aenv (Fl y.2)) * star (sgn y.1 (out2 v aenv (Gl y.2))))))
    (fun x ↦ w x * (uns (Fl x) * star (uns (Gl x))))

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

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees in
/-- The statement-14 output is supported on labels meeting the admission cells of the rest of
the step. -/
theorem step14_supported :
    Supported (Meets (postCells v)) (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hpos : (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)).PosSemidef :=
    c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have hrsdim : ∀ q ∈ HoareAddNoCarryCoherent.recs (nextBase v) (v "f"),
      q < v "dim" := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    have := recFix_fit v h (fixSlot v, false) (by simp [recFix])
    dsimp only at this; omega
  exact supported_of_satCells (postCells v) (postCells_fit v h) _
    (satCells_of_marginal _ hrsdim (postCells v) (postCells_fit v h) (postCells_rs v h) _ hpos
      Finset.univ _ _ _ hM (fun x _ hw ↦
        flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean x hw))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees in
/-- The unselected reading of statement 15, through statement 14: the parent's record
projection keeps each statement-14 pair with its projection factor. -/
theorem unselected_after_addback :
    let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let uns := fun f : Nat → Bool ↦ if f (fixSlot v) = false then (1 : ℂ) else 0
    forgetRest (v "dim") (condRecs v)
        (recordProj (v "dim") (fixSlot v) false
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) =
      forgetRest (v "dim") (condRecs v) (∑ x : S14I v,
        (w x * (uns (Fl x) * star (uns (Gl x)))) • outerOf (v "dim") (Fl x) (Gl x)) := by
  intro rs w Fl Gl uns
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrsb : ∀ q ∈ rs, nextBase v ≤ q ∧ q < recordBase v + 3 * v "f" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hq : fixSlot v < v "dim" := recFix_fit v h (fixSlot v, false) (by simp [recFix])
  have hrsdim : ∀ q ∈ rs, q < v "dim" := fun q hq' ↦ by have := hrsb q hq'; omega
  have hqrs : fixSlot v ∉ rs := fun hm ↦ by have := hrsb _ hm; omega
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have stage := marginal_stage rs (cmpRecs v ++
      HoareAddNoCarryCoherent.recs (tailBase v) (lk v)) hrsdim
    (fun q hq' ↦ by
      rcases List.mem_append.mp hq' with hq' | hq'
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq'
        have := recCmp_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using this
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq'
        have := recL2_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using this)
    (Meets (postCells v)) (meets_invariant rs (postCells v) (postCells_fit v h)
      (postCells_rs v h))
    (recordProj (v "dim") (fixSlot v) false) (fun f g ↦ uns f * star (uns g)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq' hr ↦ hoff q hq' hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show uns f * star (uns g) = uns f' * star (uns g')
      have e1 : f (fixSlot v) = f' (fixSlot v) := (hoff _ hq hqrs).1
      have e2 : g (fixSlot v) = g' (fixSlot v) := (hoff _ hq hqrs).2
      simp only [uns, e1, e2])
    (fun f g _ _ ↦ by
      change forgetRest _ _ (BaseUCom.proj (fixSlot v) (v "dim") false *
        outerOf (v "dim") f g * (BaseUCom.proj (fixSlot v) (v "dim") false)ᴴ) = _
      rw [proj_outerOf (v "dim") _ hq false f g] <;> rfl)
    _ (step14_supported F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees) Finset.univ w Fl Gl
    (fun x _ hw ↦ flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
      x hw) hM
  simpa only [condRecs, List.append_assoc, id] using stage

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 in
/-- Statement 15 of the fourth-loop step, through statement 14, at every outcome of its
second readout: the selected reading runs the parsed second lookup, comparison and
readout; the unselected reading passes unchanged with fresh readout records. -/
theorem cond_after_addback (m2 : Fin (2 ^ (v "f" + 1))) :
    let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
    let R2 := HoareAddNoCarryCoherent.recs (tailBase v) (lk v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
    let uns := fun f : Nat → Bool ↦ if f (fixSlot v) = false then (1 : ℂ) else 0
    let reads := fun f : Nat → Bool ↦
      if ewWord (rec2 v) (v "f" + 1) f = m2.val then (1 : ℂ) else 0
    let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
    let sgn := ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues
      (mxVal v (rec2 v))) (fun z ↦ table2 v aenv (Loop4FirstReadoutGraph.address v z)) m2
    let rd := HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
        (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m2
          (c_eval (condCmd v aenv)
            (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))) =
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1 *
          (sp (out (Fl x)) * star (sp (out (Gl x)))) *
          ((1 / 2 : ℂ) ^ (v "f" + 1) * (sgn (out (Fl x)) * star (sgn (out (Gl x)))))) •
          outerOf (v "dim") (rd (out (Fl x))) (rd (out (Gl x)))) +
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (uns (Fl x) * star (uns (Gl x)) * (reads (Fl x) * star (reads (Gl x))))) •
          outerOf (v "dim") (Fl x) (Gl x)) := by
  intro rs R2 w Fl Gl out sel uns reads sp sgn rd
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hrsb : ∀ q ∈ rs, nextBase v ≤ q ∧ q < recordBase v + 3 * v "f" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let sigma := c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  -- Split the parent's record measurement into its two readings.
  have hsplit : RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m2
      (c_eval (condCmd v aenv) sigma) =
      RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m2
        (c_eval (mx2Cmd v) (c_eval (cmpCmd v)
          (c_eval (lookup2Cmd v aenv) (recordProj (v "dim") (fixSlot v) true sigma)))) +
      unselectedLin v m2 sigma := by
    change RecordPartition.branch _ _ _ m2 (_ + _) = _
    simp only [RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
    rfl
  rw [hsplit, FormalRV.QParamSpec.BasisForget.forgetRest_add]
  congr 1
  · exact readout2_after_addback F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow
      cAB hcAB hrAB callees clean lookupRow2 cmpRow mxRow2 m2
  -- The unselected reading: an exact projection stage on the statement-14 marginal.
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have hq : fixSlot v < v "dim" := recFix_fit v h (fixSlot v, false) (by simp [recFix])
  have hrsdim : ∀ q ∈ rs, q < v "dim" := fun q hq' ↦ by have := hrsb q hq'; omega
  have hqrs : fixSlot v ∉ rs := fun hm ↦ by have := hrsb _ hm; omega
  have hrec2 : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hword (u u' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ rs → u q = u' q) :
      ewWord (rec2 v) (v "f" + 1) u = ewWord (rec2 v) (v "f" + 1) u' :=
    bitWord_congr _ _ _ (fun k hk ↦ hoff _ (by omega)
      (fun hm ↦ by have := hrsb _ hm; unfold rec2 at *; omega))
  have stage := marginal_stage rs (cmpRecs v ++ R2) hrsdim
    (fun q hq ↦ by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
        have := recCmp_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using this
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
        have := recL2_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using this)
    (Meets (postCells v)) (meets_invariant rs (postCells v) (postCells_fit v h)
      (postCells_rs v h))
    (unselectedLin v m2)
    (fun f g ↦ uns f * star (uns g) * (reads f * star (reads g))) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show uns f * star (uns g) * (reads f * star (reads g)) =
        uns f' * star (uns g') * (reads f' * star (reads g'))
      have e1 : f (fixSlot v) = f' (fixSlot v) := (hoff _ hq hqrs).1
      have e2 : g (fixSlot v) = g' (fixSlot v) := (hoff _ hq hqrs).2
      simp only [uns, reads, e1, e2, hword f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hword g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g _ _ ↦ by
      change forgetRest _ _ (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m2
        (BaseUCom.proj (fixSlot v) (v "dim") false * outerOf (v "dim") f g *
          (BaseUCom.proj (fixSlot v) (v "dim") false)ᴴ)) = _
      rw [proj_outerOf (v "dim") _ hq false f g, RecordPartition.branch_smul,
        branch_outerOf hrec2 m2 f g, smul_smul]
      congr 2
      simp only [uns, reads, id]
      by_cases h1 : ewWord (rec2 v) (v "f" + 1) f = m2.val <;>
        by_cases h2 : ewWord (rec2 v) (v "f" + 1) g = m2.val <;> simp [h1, h2])
    sigma (step14_supported F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees) Finset.univ w Fl Gl
    (fun x _ hw ↦ flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
      x hw) hM
  simpa only [List.append_assoc, id] using stage

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 in
/-- Statement 15 of the fourth-loop step, through statement 14, as one retained marginal:
the parsed second readout's classical records sum its outcomes on the selected reading, and the
unselected reading keeps its statement-14 pairs. -/
theorem cond_marginal :
    forgetRest (v "dim") (condRecs v)
        (c_eval (condCmd v aenv) (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) =
      forgetRest (v "dim") (condRecs v) (∑ y : S15I v, s15Weight v aenv table S a lab y •
        outerOf (v "dim") (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y)
          (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y)) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  let K := condRecs v
  let W := s15Weight v aenv table S a lab
  let Lf := s15Label v aenv (fun x ↦ s14Label v x x.2.2.1)
  let Lg := s15Label v aenv (fun x ↦ s14Label v x x.2.2.2)
  let Sel := fun m : Fin (2 ^ (v "f" + 1)) ↦ ∑ x : S14I v,
    W (Sum.inl (m, x)) • outerOf (v "dim") (Lf (Sum.inl (m, x))) (Lg (Sum.inl (m, x)))
  let Uns := ∑ x : S14I v, W (Sum.inr x) • outerOf (v "dim") (Lf (Sum.inr x)) (Lg (Sum.inr x))
  let sigma3 := c_eval (cmpCmd v)
    (c_eval (lookup2Cmd v aenv)
      (recordProj (v "dim") (fixSlot v) true
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))
  have hsplit : c_eval (condCmd v aenv)
      (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      c_eval (mx2Cmd v) sigma3 + recordProj (v "dim") (fixSlot v) false
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) := by
    change _ + _ = _
    rfl
  obtain ⟨st2, hsupp3, hmeet3⟩ := compare_after_addback F c v h hv aenv ht S a lab table hpp hrec
    hin lookupRow subRow cAB hcAB hrAB callees clean lookupRow2 cmpRow
  have hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v := by
    intro q hq
    unfold rec2
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
    rcases List.mem_append.mp hq with hq | hq
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
  have hcl : forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma3) =
      ∑ m, forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
        (c_eval (mx2Cmd v) sigma3)) :=
    readout_classical_stage F c v h (table2 v aenv) mxRow2 K hK _ hsupp3 Finset.univ _
      (fun x ↦ out2 v aenv (s14Label v x x.2.2.1)) (fun x ↦ out2 v aenv (s14Label v x x.2.2.2))
      (fun x _ hz ↦ hmeet3 x hz) st2
  have hsel (m : Fin (2 ^ (v "f" + 1))) : forgetRest (v "dim") K
      (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m (c_eval (mx2Cmd v) sigma3)) =
      forgetRest (v "dim") K (Sel m) :=
    readout2_after_addback F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB hcAB
      hrAB callees clean lookupRow2 cmpRow mxRow2 m
  have hun : forgetRest (v "dim") K (recordProj (v "dim") (fixSlot v) false
      (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) = forgetRest (v "dim") K Uns :=
    unselected_after_addback F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees
  have hsum : forgetRest (v "dim") K (∑ m, Sel m) = ∑ m, forgetRest (v "dim") K (Sel m) :=
    c_eval_finset_sum _ _ _
  calc forgetRest (v "dim") K (c_eval (condCmd v aenv)
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))
      = forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma3) + forgetRest (v "dim") K
          (recordProj (v "dim") (fixSlot v) false
            (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) := by
        rw [hsplit, FormalRV.QParamSpec.BasisForget.forgetRest_add]
    _ = (∑ m, forgetRest (v "dim") K (Sel m)) + forgetRest (v "dim") K Uns := by
        rw [hcl, hun]
        congr 1
        exact Finset.sum_congr rfl (fun m _ ↦ hsel m)
    _ = _ := by
        rw [Fintype.sum_sum_type, FormalRV.QParamSpec.BasisForget.forgetRest_add,
          Fintype.sum_prod_type, ← hsum]

end

#verify_clean postCells_fit
#verify_clean postCells_rs
#verify_clean step14_supported
#verify_clean unselected_after_addback
#verify_clean cond_after_addback
#verify_clean cond_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
