import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepCondReadout

/-!
# Fourth-loop step: statement-14 index, add-back labels and admission cells

This module gives the fourth-loop step's statement-14 index (first reading, flag reading, two basis indices),
the add-back labels after the flag readout, and the admission cells of the rest of the step. `S14I`,
`s14Label` and `s14Weight` are the index, labels and weight, `postCells`, `laterCells` and `extCells` the
cells, and `step4_cells` and `flag_meets` show that the actual labels meet them.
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
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- On the helper, the add-back output keeps only its sum on rail 1. -/
theorem addback_helper (v : String → Nat) (h : Layout v) (f : Nat → Bool) (r b m k j : Nat)
    (hk : k < v "f" + 1) (hj : j < 3) :
    label (v "accBase") (v "f") (nextBase v) (v "f")
      (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) r f) (v "dim")) b m (v "accBase" + (3 * k + j)) =
      if j = 1 then b.testBit k else false := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  simp only [label, HoareConstAddCoherent.labIn]
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
    show v "accBase" + (3 * k + j) - v "accBase" = 3 * k + j by omega,
    show (3 * k + j) % 3 = j by omega, show (3 * k + j) / 3 = k by omega]

#verify_clean addback_helper

/-- Index of the statement-14 sum: first reading, add-back reading, two basis indices. -/
abbrev S14I (v : String → Nat) : Type :=
  Fin (2 ^ (v "f" + 1)) × Fin (2 ^ 1) × Fin (2 ^ v "dim") × Fin (2 ^ v "dim")

/-- The add-back output label on a basis index of the lookup and subtraction output. -/
noncomputable def s14g (v : String → Nat) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1))
    (i : Fin (2 ^ v "dim")) : Nat → Bool :=
  label (v "accBase") (v "f") (nextBase v) (v "f")
    (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
      (v "f" + 1) r.val (labelOf (v "dim") i)) (v "dim"))
    (result (v "f") (v "trunc")
      (bitWord (fun k ↦ labelOf (v "dim") i (v "accBase" + (3 * k + 1))) (v "f" + 1)))
    m.val

/-- One flag-corrected side of a statement-14 pair. -/
noncomputable def s14Label (v : String → Nat) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    Nat → Bool :=
  s14g v x.1 x.2.1 i

/-- The add-back output label on any label (statements 5-7 through the readout). -/
noncomputable def s14gL (v : String → Nat) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1))
    (f : Nat → Bool) : Nat → Bool :=
  label (v "accBase") (v "f") (nextBase v) (v "f")
    (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
      (v "f" + 1) r.val f) (v "dim"))
    (result (v "f") (v "trunc")
      (bitWord (fun k ↦ f (v "accBase" + (3 * k + 1))) (v "f" + 1)))
    m.val

/-- One flag-corrected side on any label. -/
noncomputable def s14LabelL (v : String → Nat) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1))
    (f : Nat → Bool) : Nat → Bool :=
  s14gL v r m f

theorem s14g_eq (v : String → Nat) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1))
    (i : Fin (2 ^ v "dim")) : s14g v r m i = s14gL v r m (labelOf (v "dim") i) := rfl

theorem s14Label_eq (v : String → Nat) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    s14Label v x i = s14LabelL v x.1 x.2.1 (labelOf (v "dim") i) := rfl

/-- The actual reverse step through its second flag correction. -/
noncomputable def step14Cmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (.useq (lookup1Cmd v aenv) (.useq (subCmd v) (mx1Cmd v)))
    (.useq (cxFCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (measCmd v) (fixCmd v)))))

/-- The coefficient of a statement-14 pair: the lookup and subtraction output entry, both readout
weights and the relative phases. -/
noncomputable def s14Coeff (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "f" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
      (v "tOff") addr (2 ^ (v "w4")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (Loop4FirstReadoutGraph.address v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
  let f := labelOf (v "dim")
  let b := fun i ↦ bitWord (fun k ↦ f i (v "accBase" + (3 * k + 1))) (v "f" + 1)
  let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
    (superOf (v "dim") S a lab)
  let phase := fun (r : Fin (2 ^ (v "f" + 1))) i ↦
    ReadoutGraphFamily.sign (v "f" + 1) r.val
      (ReadoutGraphValues.word (v "f" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let kappa := fun (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) i ↦
    phase r i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))
  rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "f" + 1) * (1 / 2 : ℂ) *
    (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)

/-- The weight of a statement-14 pair: its coefficient when the two saved readings agree. -/
noncomputable def s14Weight (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  s14Coeff v aenv table S a lab x

/-- The admission cells needed after statement 14. -/
def postCells (v : String → Nat) : List (Nat × Bool) :=
  rail0 v 0 ++ carryZ v ++ flagC v ++ ppZ v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++
    recRelH v

/-- The fresh input cells beyond the fixSlot slot. -/
def laterCells (v : String → Nat) : List (Nat × Bool) :=
  recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v

/-- The cells an admitted statement-4 output label keeps clean past the subtraction. -/
def extCells (v : String → Nat) : List (Nat × Bool) :=
  carryZ v ++ flagC v ++ recAB v ++ recFix v ++ (laterCells v ++ ppZ v)

theorem laterCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ laterCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (recL2_fit v h)
    (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)

theorem extCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ extCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
    (recFix_fit v h)) (fit_app (laterCells_fit v h) (ppZ_fit v h))

theorem laterCells_gt (v : String → Nat) (h : Layout v) :
    ∀ p ∈ laterCells v, fixSlot v < p.1 := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v)
  have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  intro p hp'
  simp only [laterCells, recL2, recCmp, recMx2, recRelL, recRelH, List.mem_append,
    mem_zeroBandCells] at hp'
  rcases hp' with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩ <;> dsimp only <;> omega

/-- The add-back postcondition supplies the fixup record and a clean flag. -/
theorem addback_flag_cells (v : String → Nat) (h : Layout v)
    (f : Nat → Bool) (r b m : Nat) :
    let g := label (v "accBase") (v "f") (nextBase v) (v "f")
      (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) r f) (v "dim")) b m
    g (fixSlot v) = m.testBit 0 ∧ g (flag v) = false := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hh := acc_addr v h; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hq3 := Nat.two_pow_pos (v "w4")
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [label, fixSlot]
  · simp only [label, HoareConstAddCoherent.labIn, flag, ModAddBackRow.flagW]
    simp (disch := omega) only [ite_eq_right, ite_true, ↓reduceIte, Nat.zero_testBit, true_and]

#verify_clean addback_flag_cells

/-- A flag-corrected side of a label meeting the statement-4 cells meets the admission cells of
the rest of the step. -/
theorem s14_transfer (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (hf : Meets (extCells v) f) :
    Meets (postCells v) (s14LabelL v r m f) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v)
  have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hflag : flag v = v "accBase" + 3 * (v "f" + 1) + 2 := by
    simp only [flag, ModAddBackRow.flagW]; omega
  have hLext := extCells_fit v h
  have hLaterGt := laterCells_gt v h
  have inLater (p : Nat × Bool) (hp' : p ∈ laterCells v) : p ∈ extCells v :=
    List.mem_append_right _ (List.mem_append_left _ hp')
  intro p hp'
  unfold s14LabelL
  have off (hin' : p ∈ extCells v)
      (hhelp : p.1 < v "accBase" ∨ v "accBase" + 3 * (v "f" + 2) ≤ p.1)
      (hband : p.1 < recordBase v ∨ fixSlot v < p.1) :
      s14gL v r m f p.1 = p.2 := by
    exact (addback_readout_off v h f r.val _ m.val p.1 (hLext p hin') hhelp hband).trans
      (hf p hin')
  simp only [postCells, List.mem_append] at hp'
  rcases hp' with (((((((hr0 | hcz) | hfl) | hpz) | hl2) | hcm) | hm2) | hrl) | hrh
  · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hr0
    have := addback_helper v h f r.val
      (result (v "f") (v "trunc")
      (bitWord (fun t ↦ f (v "accBase" + (3 * t + 1))) (v "f" + 1))) m.val k 0 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "accBase" + 3 * k = v "accBase" + (3 * k + 0) by omega]
    simpa using! this
  · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hcz
    have := addback_helper v h f r.val
      (result (v "f") (v "trunc")
      (bitWord (fun t ↦ f (v "accBase" + (3 * t + 1))) (v "f" + 1))) m.val k 2 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "accBase" + 2 + 3 * k = v "accBase" + (3 * k + 2) by omega]
    simpa using! this
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    exact (addback_flag_cells v h f r.val _ m.val).2
  · have hin' : p ∈ extCells v := List.mem_append_right _ (List.mem_append_right _ hpz)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
  · have hl2' : p ∈ laterCells v := by simp only [laterCells, List.mem_append]; tauto
    have hin' := inLater p hl2'
    have hgt := hLaterGt p hl2'
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hl2
    dsimp only at hgt
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hcm
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm2
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrl
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrh
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
    (v "dim") (lookup1Cmd v aenv))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
    recSub v, lab x p.1 = p.2)

include h hv ht hpp hrec lookupRow subRow clean in
/-- The actual statement-4 output meets the extended cells, through the parsed lookup and
subtraction rows. -/
theorem step4_cells :
    satCells (v "dim") (extCells v)
      (c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v)
  have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hLaterGt := laterCells_gt v h
  exact mx_lookup_subtraction_addback_clean_with_cells F c v h hv
    (laterCells v ++ ppZ v)
    (fun p hp' ↦ by
      refine ⟨fit_app (laterCells_fit v h) (ppZ_fit v h) p hp', ?_⟩
      rcases List.mem_append.mp hp' with hl | hpz
      · exact Or.inl (by have := hLaterGt p hl; omega)
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
        right; dsimp only; omega)
    (fun p hp' hlo hhi ↦ by
      rcases List.mem_append.mp hp' with hl | hpz
      · have := hLaterGt p hl
        exfalso; omega
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
        rfl)
    aenv ht S a lab hpp hrec
    (fun x hx p hp' ↦ by
      simp only [List.mem_append] at hp'
      rcases hp' with (((((hc | hc) | hc) | hc) | (hc | hc)) | hc)
      all_goals first
        | exact clean x hx p (by simp only [List.mem_append]; tauto)
        | (obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hc
           exact hpp x hx k hk))
    lookupRow subRow

include h hv ht hpp hrec lookupRow subRow clean in
/-- Every nonzero statement-14 weight has both flag-corrected labels meeting the admission
cells of the rest of the step, derived through the parsed lookup and subtraction rows. -/
theorem flag_meets (x : S14I v) (hw : s14Weight v aenv table S a lab x ≠ 0) :
    Meets (postCells v) (s14Label v x x.2.2.1) ∧ Meets (postCells v) (s14Label v x x.2.2.2) := by
  let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
    (superOf (v "dim") S a lab)
  have hrho : rho x.2.2.1 x.2.2.2 ≠ 0 := by
    intro hz
    apply hw
    unfold s14Weight s14Coeff
    dsimp only
    simp [rho, hz]
  have hm := ReadoutGraphSupport.meets_of_satCells_entry (extCells v) (extCells_fit v h) rho
    (step4_cells F c v h hv aenv ht S a lab hpp hrec lookupRow subRow clean)
    x.2.2.1 x.2.2.2 hrho
  exact ⟨s14_transfer v h x.1 x.2.1 _ hm.1, s14_transfer v h x.1 x.2.1 _ hm.2⟩

end

#verify_clean s14_transfer
#verify_clean step4_cells
#verify_clean flag_meets

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
