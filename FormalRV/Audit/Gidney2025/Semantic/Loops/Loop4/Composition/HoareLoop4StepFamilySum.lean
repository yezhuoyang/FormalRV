import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepVented

/-!
# Fourth-loop step on the input family as a sum over readings

This module shows that the fourth-loop step's vented marginal on the input family is a sum over the readings
of the input pairs, carried through the lookup and subtraction output labels (`step_family`). The congruences
`s15LabelL_congr` and `c15L_congr` show that a statement-15 side and its coefficient read their labels only
off the lookup and subtraction records.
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
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported pairSum pairKernel)
open scoped BigOperators ComplexOrder

/-- The extended cells avoid the lookup and subtraction records. -/
theorem extCells_rs (v : String → Nat) (h : Layout v) :
    ∀ p ∈ extCells v, ∀ w ∈ subRecs v ++ lkRecs v, p.1 ≠ w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  intro p hp' w hw
  have hw' := mem_lsRecs v w hw
  simp only [extCells, List.mem_append] at hp'
  rcases hp' with ((((hcz | hfl) | hab) | hfx) | (hlt | hpz))
  · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hcz
    dsimp only
    omega
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    simp only [flag, ModAddBackRow.flagW]
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hab
    dsimp only
    omega
  · simp only [recFix, List.mem_singleton] at hfx
    subst hfx
    omega
  · have := laterCells_gt v h p hlt
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    dsimp only
    omega

/-- A statement-15 side keeps the lookup and subtraction records. -/
theorem s15LabelL_rs (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f : Nat → Bool) (hf : Meets (extCells v) f) (w : Nat)
    (hw : v "cb" ≤ w ∧ w < recordBase v + v "f") (hwd : w < v "dim") :
    s15LabelL v aenv q f w = f w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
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
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have post (p : Nat × Bool) (hp' : p ∈ recL2 v ++ recCmp v ++ recRelL v ++ recRelH v) :
      p ∈ postCells v := by
    simp only [postCells, List.mem_append] at hp' ⊢
    tauto
  have hs14 (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) : s14LabelL v r m f w = false := by
    rcases List.mem_append.mp hw with hw | hw
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      by_cases hl : w < relBase v + relW v
      · exact s14_transfer v h r m f hf (w, false) (post _ (by
          simp only [List.mem_append]
          left; right
          exact (mem_zeroBandCells _ _ _).mpr ⟨w - (relBase v), by omega,
            by rw [show relBase v + (w - (relBase v)) = w by
              omega]⟩))
      · exact s14_transfer v h r m f hf (w, false) (post _ (by
          simp only [List.mem_append]
          right
          exact (mem_zeroBandCells _ _ _).mpr ⟨w - (relBase v + relW v),
            by omega, by
              rw [show relBase v + 2 ^ half v - half v - 1 + (w - (relBase v + relW v)) = w by
                have := h.half_pow; unfold relW at *; omega]⟩))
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
  have hb : nextBase v ≤ w ∧ w < v "dim" ∧
      (w < mx2Base v ∨ relBase v ≤ w) := by
    rcases List.mem_append.mp hw with hw | hw
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      omega
    rcases List.mem_append.mp hw with hw | hw
    all_goals try rcases List.mem_append.mp hw with hw | hw
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
      have := recMx2_fit v h (mx2Base v + v "f", false)
        ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
      simp only at this
      omega
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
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
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w)
    (w : Nat) (hw : w < v "dim") (hwr : w < v "cb" ∨ recordBase v + v "f" ≤ w) :
    s15LabelL v aenv q f w = s15LabelL v aenv q f' w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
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
    (hff : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w)
    (hgg : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → g w = g' w) :
    c15L v aenv table q f g = c15L v aenv table q f' g' := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hq1 : fixSlot v < v "dim" := recFix_fit v h (fixSlot v, false) (by simp [recFix])
  have obs (u u' : Nat → Bool) (hu : Meets (extCells v) u) (hu' : Meets (extCells v) u')
      (huu : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → u w = u' w)
      (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :
      ewWord (v "addrBase") (v "w4") u = ewWord (v "addrBase") (v "w4") u' ∧
      bitWord (fun k ↦ u (v "accBase" + (3 * k + 1))) (v "f" + 1) =
        bitWord (fun k ↦ u' (v "accBase" + (3 * k + 1))) (v "f" + 1) ∧
      s14LabelL v r m u (fixSlot v) = s14LabelL v r m u' (fixSlot v) ∧
      HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
          (out2 v aenv (s14LabelL v r m u)) =
        HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
          (out2 v aenv (s14LabelL v r m u')) := by
    have ho (w : Nat) (hw : w < v "accBase" + 3 * (v "f" + 1)) :
        out2 v aenv (s14LabelL v r m u) w = out2 v aenv (s14LabelL v r m u') w :=
      out2_congr v h aenv _ _ (s14_transfer v h r m u hu) (s14_transfer v h r m u' hu')
        (fun w' hw' hwr' ↦ s14LabelL_congr v h r m u u' huu w' hw' hwr') w (by omega)
        (Or.inl (by omega))
    refine ⟨bitWord_congr _ _ _ (fun t ht ↦ huu _ (by omega) (Or.inl (by omega))),
      bitWord_congr _ _ _ (fun k hk ↦ huu _ (by omega) (Or.inl (by omega))),
      s14LabelL_congr v h r m u u' huu _ hq1 (Or.inr (by omega)), ?_⟩
    unfold HoareCompareConsume.carryPhase
    rw [bitWord_congr (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "accBase" + (3 * k + 1)))
        (fun k ↦ out2 v aenv (s14LabelL v r m u') (v "accBase" + (3 * k + 1))) (v "f" + 1)
        (fun k hk ↦ ho _ (by omega)),
      bitWord_congr (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "accBase" + 3 * k))
        (fun k ↦ out2 v aenv (s14LabelL v r m u') (v "accBase" + 3 * k)) (v "f" + 1)
        (fun k hk ↦ ho _ (by omega))]
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · obtain ⟨e2, e3, e4, e5⟩ := obs f f' hf hf' hff r m
    obtain ⟨g2, g3, g4, g5⟩ := obs g g' hg hg' hgg r m
    simp only [c15L, c14L, kL, Sum.elim_inl, e2, e3, e4, e5, g2, g3, g4, g5]
  · obtain ⟨e2, e3, e4, e5⟩ := obs f f' hf hf' hff r m
    obtain ⟨g2, g3, g4, g5⟩ := obs g g' hg hg' hgg r m
    simp only [c15L, c14L, kL, Sum.elim_inr, e2, e3, e4, g2, g3, g4]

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
/-- The fourth-loop step after the copy, on the input family: forgetting also the first
lookup's and the subtraction's records, the vented marginal is a sum over the readings of
the input pairs carried through the lookup and subtraction output labels. -/
theorem step_family :
    let L := fun x ↦ lsLabel v aenv (lab x)
    let U := copyAct v
    forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (∑ q : R15 v, ∑ x ∈ S, ∑ x' ∈ S,
          (a x * star (a x') * c15L v aenv table q (L x) (L x')) •
            outerOf (v "dim") (U (s15LabelL v aenv q (L x))) (U (s15LabelL v aenv q (L x')))) := by
  intro L U
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  let K := (relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v)
  let rs := subRecs v ++ lkRecs v
  let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
    (superOf (v "dim") S a lab)
  let tau := superOf (v "dim") S a L
  have hmax : mx2Base v + v "f" < v "dim" :=
    recMx2_fit v h (mx2Base v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
  have hrsb (w : Nat) (hw : w ∈ rs) : v "cb" ≤ w ∧ w < recordBase v + v "f" := mem_lsRecs v w hw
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
      w < v "cb" ∨ recordBase v + v "f" ≤ w := by
    by_contra hc
    push Not at hc
    apply hw
    by_cases hl : w < recordBase v
    · exact List.mem_append_right _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨w - v "cb", by omega, by omega⟩)
    · exact List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨w - recordBase v, by omega, by omega⟩)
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
    rw [copyAct_off v _ w (Or.inr (by omega))]
    exact s15LabelL_rs v h aenv q f hf w this (hrsd w hw)
  have UR (q : R15 v) (f : Nat → Bool) (hf : Adm f) (w : Nat)
      (hw : w ∈ relRecs v ++ condRecs v) : U (s15LabelL v aenv q f) w = false := by
    have hwd := hK w (List.mem_append_left _ hw)
    have hb : nextBase v ≤ w := by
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
    rw [copyAct_off v _ w (Or.inr (by omega))]
    exact s15LabelL_R v h aenv q f hf w hw
  have Ucongr (q : R15 v) (f f' : Nat → Bool) (hf : Adm f) (hf' : Adm f')
      (hff : ∀ w, w < v "dim" → w ∉ rs → f w = f' w) (w : Nat) (hw : w < v "dim")
      (hwr : w ∉ rs) : U (s15LabelL v aenv q f) w = U (s15LabelL v aenv q f') w := by
    have hff' : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w :=
      fun w hw hwr' ↦ hff w hw (fun hm ↦ by have := hrsb w hm; omega)
    simp only [U]
    by_cases hc : w < v "cb"
    · exact copyAct_congr v h _ _
        (fun w' hw' ↦ s15LabelL_congr v h aenv q f f' hf hf' hff' w' (by omega)
          (Or.inl hw')) w hc
    · rw [copyAct_off v _ w (Or.inr (by omega)),
        copyAct_off v _ w (Or.inr (by omega))]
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
    have hff : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → f w = f' w :=
      fun w hw hwr ↦ (hoff w hw (fun hm ↦ by have := hrsb w hm; omega)).1
    have hgg : ∀ w, w < v "dim" → (w < v "cb" ∨ recordBase v + v "f" ≤ w) → g w = g' w :=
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
    clean cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb cS hvS htS hA hB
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

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
