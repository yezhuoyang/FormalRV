import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepMarginal

/-!
# Fourth-loop step: vent loops cancelling the readout table signs

This module shows that, under the two table laws, each vent loop of the fourth-loop step cancels its readout's
table sign on every admitted pair, and that the weights that remain carry no table-dependent readout sign.
`vent_readout_cancel` and `s15_vents` are the cancellations, and `s14Vented` and `s15Vented` the vented
weights.
-/


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppProd_eq)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (ppUpto_split)
open TableLoop (tblAcc_eq_anfFold_bit)
open SubmaskPP (subProd_eq_ppProd)
open FormalRV.Shor.ProgramAdapters.CircPairRail (cifKappa)
open scoped BigOperators

/-- Under the table law, the vents on a readout's records apply the readout's sign of the
looked-up word, on a product label of the looked-up address. -/
theorem vent_eq_sign (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat) (cube m ad : Nat)
    (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ half v → f (v "ppBase" + lo) = ppUpto ad lo (half v))
    (hh : ∀ hi, hi < 2 ^ rest v → f (v "ppBase" + 2 ^ half v + hi) =
      ppUpto (ad / 2 ^ half v) hi (rest v)) :
    (∏ b ∈ Finset.range (v "f" + 1),
        if m.testBit b then ventSign v tb (cube * 4096) b f else 1) =
      ReadoutGraphFamily.sign (v "f" + 1) m
        (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) cube ad (2 ^ (v "w4"))) := by
  rw [sign_eq_prod]
  refine Finset.prod_congr rfl (fun b hb ↦ ?_)
  rw [HoareLoop4StepChannel.ventSign_eq v h tanf tb cube b ad (Finset.mem_range.mp hb) hlaw f hl hh]

/-- Hence the vents cancel that readout sign. -/
theorem vent_readout_cancel (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
    (cube m ad : Nat)
    (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ half v → f (v "ppBase" + lo) = ppUpto ad lo (half v))
    (hh : ∀ hi, hi < 2 ^ rest v → f (v "ppBase" + 2 ^ half v + hi) =
      ppUpto (ad / 2 ^ half v) hi (rest v)) :
    ReadoutGraphFamily.sign (v "f" + 1) m
        (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) cube ad (2 ^ (v "w4"))) *
      (∏ b ∈ Finset.range (v "f" + 1),
        if m.testBit b then ventSign v tb (cube * 4096) b f else 1) = 1 := by
  rw [vent_eq_sign v h tanf tb cube m ad hlaw f hl hh, sign_mul_self]

/-- A readout's sign of the table word at a label's own address. -/
noncomputable def tableSign (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : ℂ :=
  ReadoutGraphFamily.sign (v "f" + 1) m
    (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) cube
      (ewWord (v "addrBase") (v "w4") w) (2 ^ (v "w4")))

/-- On the step's product labels, the two vent loops apply the first and second readouts'
signs of the two table words at each side's own address, under the two table laws. -/
theorem ventPhase_signs (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
    (hA : VentLaw v tanf tb (v "tOff")) (hB : VentLaw v tanf tb (v "tOff" + 2 ^ (v "w4")))
    (u u' : Nat → Bool)
    (hpu : ∀ j < 2 ^ (v "w4"), u (v "ppBase" + j) = false)
    (hpu' : ∀ j < 2 ^ (v "w4"), u' (v "ppBase" + j) = false)
    (h1 : ∀ b < v "f" + 1, u (recordBase v + v "f" + b) = u' (recordBase v + v "f" + b))
    (h2 : ∀ b < v "f" + 1, u (rec2 v + b) = u' (rec2 v + b)) :
    ventPhase v tb (productsLabel v u) (productsLabel v u') =
      tableSign v tanf (v "tOff") (ewWord (recordBase v + v "f") (v "f" + 1) u) u *
        tableSign v tanf (v "tOff" + 2 ^ (v "w4")) (ewWord (rec2 v) (v "f" + 1) u) u *
        star (tableSign v tanf (v "tOff") (ewWord (recordBase v + v "f") (v "f" + 1) u') u' *
          tableSign v tanf (v "tOff" + 2 ^ (v "w4")) (ewWord (rec2 v) (v "f" + 1) u')
            u') := by
  have hg := geo v h
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hr1 (w : Nat → Bool) (b : Nat) (hb : b < v "f" + 1) :
      productsLabel v w (recordBase v + v "f" + b) = w (recordBase v + v "f" + b) :=
    productsLabel_record v h w _ (by omega)
  have hr2 (w : Nat → Bool) (b : Nat) (hb : b < v "f" + 1) :
      productsLabel v w (rec2 v + b) = w (rec2 v + b) :=
    productsLabel_record v h w _ (by unfold rec2; omega)
  have side (cube : Nat) (hlaw : VentLaw v tanf tb cube) (rec : Nat) (w : Nat → Bool)
      (hpw : ∀ j < 2 ^ (v "w4"), w (v "ppBase" + j) = false)
      (hrw : ∀ b < v "f" + 1, productsLabel v w (rec + b) = w (rec + b)) :
      (∏ b ∈ Finset.range (v "f" + 1),
        if productsLabel v w (rec + b) then ventSign v tb (cube * 4096) b (productsLabel v w)
        else 1) = tableSign v tanf cube (ewWord rec (v "f" + 1) w) w := by
    have hb := productsLabel_band v h w hpw
    unfold tableSign
    rw [← vent_eq_sign v h tanf tb cube (ewWord rec (v "f" + 1) w)
      (ewWord (v "addrBase") (v "w4") w) hlaw (productsLabel v w)
      (fun lo hlo ↦ by
        rw [hb.1 lo hlo]
        exact ppUpto_congr _ _ _ _ (fun k hk ↦ by
          rw [testBit_bitWord _ _ _ hk, testBit_bitWord _ _ _ (by omega)]))
      (fun hi hhi ↦ by
        rw [hb.2 hi hhi]
        exact ppUpto_congr _ _ _ _ (fun k hk ↦ by
          rw [testBit_bitWord _ _ _ hk, Nat.testBit_div_two_pow,
            testBit_bitWord _ _ _ (by omega)]
          congr 1
          omega))]
    refine Finset.prod_congr rfl (fun b hb' ↦ ?_)
    rw [hrw b (Finset.mem_range.mp hb'), testBit_bitWord _ _ _ (Finset.mem_range.mp hb')]
  unfold ventPhase
  rw [FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa_agree _ _ _ _ _ _ _ _ _
      (fun b hb ↦ by rw [hr1 u b hb, hr1 u' b hb]; exact h1 b hb),
    show mx2Base v = rec2 v from rfl,
    FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa_agree _ _ _ _ _ _ _ _ _
      (fun b hb ↦ by rw [hr2 u b hb, hr2 u' b hb]; exact h2 b hb)]
  simp only [HoareLoop4PhaseConsume.grid_sign_self]
  rw [side _ hA _ u hpu (hr1 u), side _ hA _ u' hpu' (hr1 u'), side _ hB _ u hpu (hr2 u),
    side _ hB _ u' hpu' (hr2 u'), star_mul]
  ring

#verify_clean vent_eq_sign
#verify_clean vent_readout_cancel
#verify_clean ventPhase_signs

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators

/-- The add-back and readout output carries the first reading on its record band. -/
theorem addback_readout_record (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (r b m k : Nat) (hk : k < v "f" + 1) :
    label (v "accBase") (v "f") (nextBase v) (v "f")
      (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) r f) (v "dim")) b m (recordBase v + v "f" + k) = r.testBit k := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  have hq : recordBase v + v "f" + k < v "dim" :=
    recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [ite_eq_right]
  rw [testBit_bitWord _ _ _ hq]
  exact HoareXReadoutInstrument.branch_record _ _ _ _ _ f k hk

/-- Each statement-14 side keeps its first reading on the first readout's records. -/
theorem s14Label_mx1 (v : String → Nat) (h : Layout v) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    ewWord (recordBase v + v "f") (v "f" + 1) (s14Label v x i) = x.1.val := by
  apply (bitWord_eq_iff _ _ _ x.1.isLt).mpr
  intro k hk
  show s14Label v x i (recordBase v + v "f" + k) = x.1.val.testBit k
  unfold s14Label s14g
  exact addback_readout_record v h _ _ _ _ k hk

/-- Each statement-14 side keeps its basis index's address. -/
theorem s14Label_addr (v : String → Nat) (h : Layout v) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    ewWord (v "addrBase") (v "w4") (s14Label v x i) =
      ewWord (v "addrBase") (v "w4") (labelOf (v "dim") i) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  apply bitWord_congr
  intro t ht
  show s14Label v x i (v "addrBase" + t) = labelOf (v "dim") i (v "addrBase" + t)
  unfold s14Label s14g
  exact addback_readout_off v h _ _ _ _ _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))

/-- A statement-15 side keeps its statement-14 side's first reading and address, and reads the
second readout's outcome (selected) or zero (unselected) on its records. -/
theorem s15Label_words (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (pick : S14I v → Nat → Bool) (y : S15I v)
    (hp : Meets (postCells v) (pick (y.elim Prod.snd id))) :
    ewWord (recordBase v + v "f") (v "f" + 1) (s15Label v aenv pick y) =
        ewWord (recordBase v + v "f") (v "f" + 1) (pick (y.elim Prod.snd id)) ∧
      ewWord (v "addrBase") (v "w4") (s15Label v aenv pick y) =
        ewWord (v "addrBase") (v "w4") (pick (y.elim Prod.snd id)) ∧
      ewWord (rec2 v) (v "f" + 1) (s15Label v aenv pick y) =
        y.elim (fun z ↦ z.1.val) (fun _ ↦ 0) := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  rcases y with ⟨m2, x⟩ | x
  · have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (v "w4") ≤ q ∨
        q < v "ppBase") (hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j)
        (hr : ∀ j < v "f" + 1, q ≠ rec2 v + j) :
        s15Label v aenv pick (Sum.inl (m2, x)) q = pick x q := by
      show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
        (out2 v aenv (pick x)) q = pick x q
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hpos hr]
      exact out2_off v h aenv (pick x) hp q hq hlo hpos
    refine ⟨bitWord_congr _ _ _ (fun k hk ↦ keep _ (by
        have := recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using! this) (Or.inl (by omega)) (fun j _ ↦ by omega)
        (fun j _ ↦ by unfold rec2; omega)),
      bitWord_congr _ _ _ (fun k hk ↦ keep _ (by omega) (Or.inr (by omega))
        (fun j _ ↦ by omega) (fun j _ ↦ by unfold rec2; omega)), ?_⟩
    show ewWord (rec2 v) (v "f" + 1) (HoareXReadoutInstrument.branch (v "accBase") 3
      (rec2 v) (v "f" + 1) m2.val (out2 v aenv (pick x))) = m2.val
    apply (bitWord_eq_iff _ _ _ m2.isLt).mpr
    intro k hk
    exact HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk
  · refine ⟨rfl, rfl, ?_⟩
    show ewWord (rec2 v) (v "f" + 1) (pick x) = 0
    apply (bitWord_eq_iff _ _ _ (Nat.two_pow_pos _)).mpr
    intro k hk
    rw [Nat.zero_testBit]
    have hm : (rec2 v + k, false) ∈ recMx2 v := (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
    exact hp (rec2 v + k, false) (by simp only [postCells, List.mem_append]; tauto)

#verify_clean addback_readout_record
#verify_clean s14Label_mx1
#verify_clean s14Label_addr
#verify_clean s15Label_words

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor)
open ReadoutGraphSupport (Meets)
open scoped BigOperators

/-- A table sign reads its label only through the address. -/
theorem tableSign_congr (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat) (w w' : Nat → Bool)
    (hw : ewWord (v "addrBase") (v "w4") w = ewWord (v "addrBase") (v "w4") w') :
    tableSign v tanf cube m w = tableSign v tanf cube m w' := by
  unfold tableSign
  rw [hw]

/-- A statement-15 side of an admitted statement-14 side meets the suffix cells. -/
theorem s15Label_suffix (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (pick : S14I v → Nat → Bool) (y : S15I v)
    (hp : Meets (postCells v) (pick (y.elim Prod.snd id))) :
    Meets (suffixCells v) (s15Label v aenv pick y) := by
  rcases y with ⟨m2, x⟩ | x
  · exact readout2_label_meets v h aenv m2.val (pick x) hp
  · exact postCells_suffix v (pick x) hp

/-- On an admitted statement-15 pair, the two vent loops apply the table signs of the first
reading and of the second outcome (zero when unselected) at the pair's two basis addresses,
under the two table laws. -/
theorem s15_vents (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
    (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (v "w4")))
    (y : S15I v)
    (hf : Meets (postCells v) (s14Label v (y.elim Prod.snd id) (y.elim Prod.snd id).2.2.1))
    (hg : Meets (postCells v) (s14Label v (y.elim Prod.snd id) (y.elim Prod.snd id).2.2.2)) :
    let x := y.elim Prod.snd id
    let m2 := y.elim (fun z ↦ z.1.val) (fun _ ↦ 0)
    let T := fun (cube m : Nat) (i : Fin (2 ^ v "dim")) ↦
      tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i)
    ventPhase v tb (productsLabel v (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y))
        (productsLabel v (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y)) =
      T (v "tOff") x.1.val x.2.2.1 * T (v "tOff" + 2 ^ (v "w4")) m2 x.2.2.1 *
        star (T (v "tOff") x.1.val x.2.2.2 * T (v "tOff" + 2 ^ (v "w4")) m2 x.2.2.2) := by
  intro x m2 T
  have wf := s15Label_words v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y hf
  have wg := s15Label_words v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y hg
  have sf := s15Label_suffix v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y hf
  have sg := s15Label_suffix v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y hg
  have pp (u : Nat → Bool) (hu : Meets (suffixCells v) u) :
      ∀ j < 2 ^ (v "w4"), u (v "ppBase" + j) = false := fun j hj ↦
    hu _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)))
  have r1f : ewWord (recordBase v + v "f") (v "f" + 1)
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y) = x.1.val :=
    wf.1.trans (s14Label_mx1 v h x x.2.2.1)
  have r1g : ewWord (recordBase v + v "f") (v "f" + 1)
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y) = x.1.val :=
    wg.1.trans (s14Label_mx1 v h x x.2.2.2)
  have af : ewWord (v "addrBase") (v "w4")
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y) =
      ewWord (v "addrBase") (v "w4") (labelOf (v "dim") x.2.2.1) :=
    wf.2.1.trans (s14Label_addr v h x x.2.2.1)
  have ag : ewWord (v "addrBase") (v "w4")
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y) =
      ewWord (v "addrBase") (v "w4") (labelOf (v "dim") x.2.2.2) :=
    wg.2.1.trans (s14Label_addr v h x x.2.2.2)
  have hv := ventPhase_signs v h (arrAt aenv "Tanf") tb hA hB _ _ (pp _ sf) (pp _ sg)
    (bits_of_words _ _ _ _ (r1f.trans r1g.symm))
    (bits_of_words _ _ _ _ (wf.2.2.trans wg.2.2.symm))
  rw [hv, r1f, r1g, wf.2.2, wg.2.2,
    tableSign_congr v _ (v "tOff") _ _ _ af, tableSign_congr v _ (v "tOff") _ _ _ ag,
    tableSign_congr v _ (v "tOff" + 2 ^ (v "w4")) _ _ _ af,
    tableSign_congr v _ (v "tOff" + 2 ^ (v "w4")) _ _ _ ag] <;> rfl

#verify_clean tableSign_congr
#verify_clean s15Label_suffix
#verify_clean s15_vents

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
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open GidneyEkera2021.SemanticProof (ppUpto_congr)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor)
open HoareModAddBackChain (wrap)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The second readout's pair sign is the second table's sign at the label's address. -/
theorem mx2_sign (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (m2 : Fin (2 ^ (v "f" + 1))) (u : Nat → Bool) :
    ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
      (fun z ↦ table2 v aenv (Loop4FirstReadoutGraph.address v z)) m2 u =
      tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (v "w4")) m2.val u := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hr2 : v "cb" ≤ rec2 v := rec2_ge v h
  show ReadoutGraphFamily.sign (v "f" + 1) m2.val (ReadoutGraphValues.word (v "f" + 1)
      ((table2 v aenv (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical
        (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v))) u)) : Nat) : ℂ)) = _
  rw [mx_retained_address v h (rec2 v) hr2 u]
  unfold tableSign table2
  exact sign_congr _ _ _ _ (fun k hk ↦ ReadoutGraphValues.word_nat _ _ _ hk)

/-- The first readout's sign of the initial rail-0 word at a basis index's address. -/
noncomputable def initSign (v : String → Nat) (table : Nat → Nat) (r : Nat)
    (i : Fin (2 ^ v "dim")) : ℂ :=
  ReadoutGraphFamily.sign (v "f" + 1) r
    (table (ewWord (v "addrBase") (v "w4") (labelOf (v "dim") i)))

/-- The statement-14 weight after the first vent: its lookup-table readout sign removed. -/
noncomputable def s14Vented (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  let b := fun i ↦ bitWord (fun k ↦ labelOf (v "dim") i (v "accBase" + (3 * k + 1)))
    (v "f" + 1)
  let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
    (superOf (v "dim") S a lab)
  let kappa := fun (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) i ↦
    initSign v table r.val i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))
  rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "f" + 1) * (1 / 2 : ℂ) *
    (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)

/-- The statement-15 weight after both vents: no table-dependent readout sign remains. -/
noncomputable def s15Vented (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) : S15I v → ℂ :=
  let w := s14Vented v aenv table S a lab
  let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
  let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
  let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
  let uns := fun f : Nat → Bool ↦ if f (fixSlot v) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
  Sum.elim
    (fun y ↦ w y.2 * (sel (Fl y.2) * star (sel (Gl y.2))) * 1 *
      (sp (out2 v aenv (Fl y.2)) * star (sp (out2 v aenv (Gl y.2)))) *
      (1 / 2 : ℂ) ^ (v "f" + 1))
    (fun x ↦ w x * (uns (Fl x) * star (uns (Gl x))))

/-- The first-table signs a statement-14 weight carries. -/
theorem s14Weight_split (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) :
    let T := fun i : Fin (2 ^ v "dim") ↦
      tableSign v (arrAt aenv "Tanf") (v "tOff") x.1.val (labelOf (v "dim") i)
    s14Weight v aenv table S a lab x =
      s14Vented v aenv table S a lab x * (T x.2.2.1 * star (T x.2.2.2)) := by
  intro T
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hrel : v "cb" ≤ recordBase v + v "f" := by
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
    omega
  simp only [s14Weight, s14Coeff, s14Vented, T]
  rw [sign_word_xor, sign_word_xor,
    mx_retained_address v h (recordBase v + v "f") hrel (labelOf (v "dim") x.2.2.1),
    mx_retained_address v h (recordBase v + v "f") hrel (labelOf (v "dim") x.2.2.2)]
  simp only [initSign, tableSign, star_mul']
  ring

#verify_clean mx2_sign
#verify_clean s14Weight_split

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
