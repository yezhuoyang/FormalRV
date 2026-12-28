import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictPairs

/-!
# Strict reverse step: the second readout and statement 14

One outcome of the second readout through its parsed row (`cond_readout_stage`), the classical
records of that readout (`readout_classical_stage`), and the label map of statement 14 with its
transfer (`s14Label`, `s14LabelL`, `step14Cmd`, `s14_transfer`). `HoareUnloop3StrictReadout`
continues with the flag and statement 15.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.ReadoutGraphCaller

open scoped BigOperators Classical
open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareReadoutContracts (Geometry)
open ReadoutGraphChannel (signedKet graphKet)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)

/-- The readout's selected-branch phase of a basis label, for a caller table `beta`. -/
noncomputable def pairSign (v : String → Nat) (beta : Nat → Nat) (m : Fin (2 ^ v "W"))
    (f : Nat → Bool) : ℂ :=
  ReadoutGraphFamily.sign (v "W") m.val
    (ReadoutGraphValues.word (v "W") ((beta (canonical v f) : Nat) : ℂ))

/-- The parsed readout row determines each selected branch of every admitted cross term. -/
theorem row_on_pair (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (beta : Nat → Nat) (f g : Nat → Bool)
    (hf : ∀ k < v "W", f (v "cb" + k) = false ∧ g (v "cb" + k) = false)
    (hw : ∀ k < v "W", f (v "base" + v "stride" * k) = (beta (canonical v f)).testBit k ∧
      g (v "base" + v "stride" * k) = (beta (canonical v g)).testBit k)
    (m : Fin (2 ^ v "W")) :
    RecordPartition.branch (v "dim") (v "cb") (v "W") m (c_eval C (outerOf (v "dim") f g)) =
      ((1 / 2 : ℂ) ^ v "W" * (pairSign v beta m f * star (pairSign v beta m g))) •
        outerOf (v "dim")
          (HoareXReadoutInstrument.branch (v "base") (v "stride") (v "cb") (v "W") m.val f)
          (HoareXReadoutInstrument.branch (v "base") (v "stride") (v "cb") (v "W") m.val g) := by
  have e1 := graphKet_basis v hg f beta (fun k hk ↦ (hf k hk).1) (fun k hk ↦ (hw k hk).1)
  have e2 := graphKet_basis v hg g beta (fun k hk ↦ (hf k hk).2) (fun k hk ↦ (hw k hk).2)
  have hs := ReadoutGraphChannel.selected_pairs F c v hc hr hg ht C rows
    (Pi.single (canonical v f) 1) (Pi.single (canonical v g) 1) (fun z ↦ (beta z : ℂ)) m
  rw [e1, e2, signedKet_basis v hg f _ m, signedKet_basis v hg g _ m] at hs
  unfold outerOf
  rw [hs]
  simp only [pairSign, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-- The parsed readout row makes the records of every admitted cross term classical. -/
theorem classical_on_pair (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (beta : Nat → Nat) (f g : Nat → Bool)
    (hf : ∀ k < v "W", f (v "cb" + k) = false ∧ g (v "cb" + k) = false)
    (hw : ∀ k < v "W", f (v "base" + v "stride" * k) = (beta (canonical v f)).testBit k ∧
      g (v "base" + v "stride" * k) = (beta (canonical v g)).testBit k) :
    RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W") (c_eval C (outerOf (v "dim") f g)) := by
  have e1 := graphKet_basis v hg f beta (fun k hk ↦ (hf k hk).1) (fun k hk ↦ (hw k hk).1)
  have e2 := graphKet_basis v hg g beta (fun k hk ↦ (hf k hk).2) (fun k hk ↦ (hw k hk).2)
  have hs := ReadoutGraphChannel.classical_pairs F c v hc hr hg ht C rows
    (Pi.single (canonical v f) 1) (Pi.single (canonical v g) 1) (fun z ↦ (beta z : ℂ))
  rw [e1, e2] at hs
  exact hs

#verify_clean row_on_pair
#verify_clean classical_on_pair

end FormalRV.Audit.Gidney2025.ReadoutGraphCaller


set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareUnloop3StepLowering
open ReadoutGraphSupport (Supported marginal_stage evalLin)
open scoped BigOperators ComplexOrder

/-- The second lookup's table word at an address. -/
noncomputable def table2 (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
    (v "tOff" + 2 ^ (2 * v "w3")) addr (2 ^ (2 * v "w3"))

/-- The second readout's record base. -/
def rec2 (v : String → Nat) : Nat := records v + 4 * v "ell" + 4

/-- Admission to the second readout: fresh records, and rail 0 holds a table word at the
label's own address. -/
def ReadoutAdm (v : String → Nat) (tbl : Nat → Nat) (f : Nat → Bool) : Prop :=
  (∀ k < v "ell" + 1, f (rec2 v + k) = false) ∧
    ∀ k < v "ell" + 1, f (v "helpBase" + 3 * k) =
      (tbl (bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3"))).testBit k

/-- One selected outcome of a readout, as a linear map. -/
noncomputable def selectLin {dim : Nat} (C : BaseCom dim) (rec W : Nat) (m : Fin (2 ^ W)) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun rho := RecordPartition.branch dim rec W m (c_eval C rho)
  map_add' x y := by
    simp only [c_eval_add, RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
  map_smul' k x := by
    simp only [c_eval_smul, RecordPartition.branch_smul, RingHom.id_apply]

/-- Admission to the second readout survives changes to forgotten record wires. -/
theorem readoutAdm_invariant (v : String → Nat) (h : Layout v) (tbl : Nat → Nat)
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v) (f f' : Nat → Bool)
    (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) (hf : ReadoutAdm v tbl f) :
    ReadoutAdm v tbl f' := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hr2 : v "cb" ≤ rec2 v := by unfold rec2 records; omega
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have haddr : bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3") =
      bitWord (fun t ↦ f' (v "addrBase" + t)) (2 * v "w3") :=
    bitWord_congr _ _ _ (fun t ht ↦ hoff _ (by omega)
      (fun hm ↦ by have := (hK _ hm).1; omega))
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [← hoff _ (by omega) (fun hm ↦ by have := (hK _ hm).2; omega)]
    exact hf.1 k hk
  · rw [← hoff _ (by omega) (fun hm ↦ by have := (hK _ hm).1; omega), ← haddr]
    exact hf.2 k hk

/-- The parsed second-readout row on an admitted pair: its records are classical, and each
outcome has the exact weight, phases and branch labels. -/
theorem readout2_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tbl : Nat → Nat)
    (rows : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (f g : Nat → Bool) (hf : ReadoutAdm v tbl f) (hg : ReadoutAdm v tbl g) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v))
    let sgn := ReadoutGraphCaller.pairSign rv (fun z ↦ tbl (mxAddress v z))
    let out := fun m : Nat ↦
      HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m
    RecordPartition.ClassicalOn (v "dim") (rec2 v) (v "ell" + 1)
        (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) ∧
      ∀ m : Fin (2 ^ (v "ell" + 1)),
        RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
            (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) =
          ((1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn m f * star (sgn m g))) •
            outerOf (v "dim") (out m.val f) (out m.val g) := by
  intro rv sgn out
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hr2 : v "cb" ≤ rec2 v := by unfold rec2 records; omega
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hcb : v "addrBase" ≤ rec2 v := by omega
  have hgeo := ReadoutGraphCells.absolute_geometry _ (mx_geometry v h (rec2 v) hcb hfit)
  have hbeta (u : Nat → Bool) : tbl (mxAddress v (ReadoutGraphCaller.canonical rv u)) =
      tbl (bitWord (fun t ↦ u (v "addrBase" + t)) (2 * v "w3")) :=
    congrArg tbl (mx_retained_address v h (rec2 v) hr2 u)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v (rec2 v))
  have hrec : ∀ k < v "ell" + 1, f (rec2 v + k) = false ∧ g (rec2 v + k) = false :=
    fun k hk ↦ ⟨hf.1 k hk, hg.1 k hk⟩
  have hword : ∀ k < v "ell" + 1,
      f (v "helpBase" + 3 * k) =
          (tbl (mxAddress v (ReadoutGraphCaller.canonical rv f))).testBit k ∧
        g (v "helpBase" + 3 * k) =
          (tbl (mxAddress v (ReadoutGraphCaller.canonical rv g))).testBit k := by
    intro k hk
    rw [hbeta f, hbeta g]
    exact ⟨hf.2 k hk, hg.2 k hk⟩
  exact ⟨ReadoutGraphCaller.classical_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) rv hc rfl hgeo
      (Nat.zero_le _) (mx2Cmd v) rows (fun z ↦ tbl (mxAddress v z)) f g hrec hword,
    fun m ↦ ReadoutGraphCaller.row_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) rv hc rfl hgeo
      (Nat.zero_le _) (mx2Cmd v) rows (fun z ↦ tbl (mxAddress v z)) f g hrec hword m⟩

/-- One outcome of the actual second readout, through its parsed row, on a retained pair-sum
marginal: each pair gains the exact readout weight and phases and the readout's branch label. -/
theorem cond_readout_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tbl : Nat → Nat)
    (rows : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v)
    (sigma : DensityMat (v "dim")) (hsigma : Supported (ReadoutAdm v tbl) sigma)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → ReadoutAdm v tbl (Fl x) ∧ ReadoutAdm v tbl (Gl x))
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x)))
    (m : Fin (2 ^ (v "ell" + 1))) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v))
    let sgn := ReadoutGraphCaller.pairSign rv (fun z ↦ tbl (mxAddress v z)) m
    let out := HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m.val
    forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
        (c_eval (mx2Cmd v) sigma)) =
      forgetRest (v "dim") K (∑ x ∈ T,
        (w x * ((1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn (Fl x) * star (sgn (Gl x))))) •
          outerOf (v "dim") (out (Fl x)) (out (Gl x))) := by
  intro rv sgn out
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hr2 : v "cb" ≤ rec2 v := by unfold rec2 records; omega
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  have haddr (f f' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) :
      bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3") =
        bitWord (fun t ↦ f' (v "addrBase" + t)) (2 * v "w3") :=
    bitWord_congr _ _ _ (fun t ht ↦ hoff _ (by omega)
      (fun hm ↦ by have := (hK _ hm).1; omega))
  have hsgn (f f' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) :
      sgn f = sgn f' := by
    simp only [sgn, ReadoutGraphCaller.pairSign]
    rw [mx_retained_address v h (rec2 v) hr2 f, mx_retained_address v h (rec2 v) hr2 f',
      haddr f f' hoff]
  have stage := marginal_stage K [] hKdim (by simp) (ReadoutAdm v tbl)
    (readoutAdm_invariant v h tbl K hK)
    (selectLin (mx2Cmd v) (rec2 v) (v "ell" + 1) m)
    (fun f g ↦ (1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn f * star (sgn g))) out
    (fun f _ q hq ↦ HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
      (fun k hk ↦ by have := (hK q hq).1; omega) (fun k hk ↦ by have := (hK q hq).2; omega))
    (fun f f' _ _ hoff q hq hr ↦ by
      show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m.val f q =
        HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m.val f' q
      by_cases hd : ∃ k < v "ell" + 1, q = v "helpBase" + 3 * k
      · obtain ⟨k, hk, rfl⟩ := hd
        have hsep : ∀ a b, a < v "ell" + 1 → b < v "ell" + 1 →
            v "helpBase" + 3 * a ≠ rec2 v + b := fun a b _ _ ↦ by omega
        rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ f (by decide) hsep k hk,
          HoareXReadoutInstrument.branch_data _ _ _ _ _ f' (by decide) hsep k hk]
      by_cases hrc : ∃ k < v "ell" + 1, q = rec2 v + k
      · obtain ⟨k, hk, rfl⟩ := hrc
        rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ f k hk,
          HoareXReadoutInstrument.branch_record _ _ _ _ _ f' k hk]
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f
          (fun k hk he ↦ hd ⟨k, hk, he⟩) (fun k hk he ↦ hrc ⟨k, hk, he⟩),
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f'
          (fun k hk he ↦ hd ⟨k, hk, he⟩) (fun k hk he ↦ hrc ⟨k, hk, he⟩)]
      exact hoff q hq hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show (1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn f * star (sgn g)) =
        (1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn f' * star (sgn g'))
      rw [hsgn f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hsgn g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g hf hg ↦ by
      have hrow : RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
          (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) =
          ((1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn f * star (sgn g))) •
            outerOf (v "dim") (out f) (out g) := (readout2_pair F c v h tbl rows f g hf hg).2 m
      show forgetRest (v "dim") ([] ++ K) (RecordPartition.branch (v "dim") (rec2 v)
        (v "ell" + 1) m (c_eval (mx2Cmd v) (outerOf (v "dim") f g))) = _
      rw [hrow])
    sigma hsigma T w Fl Gl hmeet he
  simpa only [List.nil_append] using! stage

/-- The actual second readout's records are classical on a retained pair-sum marginal: the
marginal of its output is the sum of its outcome branches' marginals. -/
theorem readout_classical_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tbl : Nat → Nat)
    (rows : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v)
    (sigma : DensityMat (v "dim")) (hsigma : Supported (ReadoutAdm v tbl) sigma)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → ReadoutAdm v tbl (Fl x) ∧ ReadoutAdm v tbl (Gl x))
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma) =
      ∑ m, forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
        (c_eval (mx2Cmd v) sigma)) := by
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    evalLin (mx2Cmd v) - ∑ m, selectLin (mx2Cmd v) (rec2 v) (v "ell" + 1) m
  have hD (x : DensityMat (v "dim")) : D x = c_eval (mx2Cmd v) x -
      ∑ m, RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m (c_eval (mx2Cmd v) x) := by
    show evalLin (mx2Cmd v) x -
      (∑ m, selectLin (mx2Cmd v) (rec2 v) (v "ell" + 1) m) x = _
    rw [LinearMap.coe_sum, Finset.sum_apply]
    rfl
  have stage := marginal_stage K [] hKdim (by simp) (ReadoutAdm v tbl)
    (readoutAdm_invariant v h tbl K hK) D (fun _ _ ↦ (0 : ℂ)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [hD, sub_eq_zero.mpr (readout2_pair F c v h tbl rows f g hf hg).1, zero_smul])
    sigma hsigma T w Fl Gl hmeet he
  have h0 : forgetRest (v "dim") K (0 : DensityMat (v "dim")) = 0 := by
    simpa using! forgetRest_smul (v "dim") K 0
      (0 : DensityMat (v "dim"))
  have hz : forgetRest (v "dim") K (D sigma) = 0 := by
    simpa only [List.nil_append, mul_zero, zero_smul, Finset.sum_const_zero, h0] using! stage
  calc forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma)
      = forgetRest (v "dim") K (D sigma + ∑ m, RecordPartition.branch (v "dim") (rec2 v)
          (v "ell" + 1) m (c_eval (mx2Cmd v) sigma)) := by rw [hD, sub_add_cancel]
    _ = _ := by
      rw [forgetRest_add, hz, zero_add]
      exact c_eval_finset_sum _ _ _

#verify_clean readoutAdm_invariant
#verify_clean readout2_pair
#verify_clean cond_readout_stage
#verify_clean readout_classical_stage

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- On the helper, the add-back output keeps only its sum on rail 1. -/
theorem addback_helper (v : String → Nat) (h : Layout v) (f : Nat → Bool) (r b m k j : Nat)
    (hk : k < v "ell" + 1) (hj : j < 3) :
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m (v "helpBase" + (3 * k + j)) =
      if j = 1 then b.testBit k else false := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  simp only [label, HoareConstAddCoherent.labIn]
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
    show v "helpBase" + (3 * k + j) - v "helpBase" = 3 * k + j by omega,
    show (3 * k + j) % 3 = j by omega, show (3 * k + j) / 3 = k by omega]

#verify_clean addback_helper

/-- Index of the statement-14 sum: first reading, add-back reading, two basis indices. -/
abbrev S14I (v : String → Nat) : Type :=
  Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1) × Fin (2 ^ v "dim") × Fin (2 ^ v "dim")

/-- The add-back output label on a basis index of the lookup and subtraction output. -/
noncomputable def s14g (v : String → Nat) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1))
    (i : Fin (2 ^ v "dim")) : Nat → Bool :=
  label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
    (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
      (v "ell" + 1) r.val (labelOf (v "dim") i)) (v "dim"))
    (result (v "ell") (v "modulus")
      (bitWord (fun k ↦ labelOf (v "dim") i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)))
    m.val

/-- One flag-corrected side of a statement-14 pair. -/
noncomputable def s14Label (v : String → Nat) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    Nat → Bool :=
  update (s14g v x.1 x.2.1 i) (fixup v + 1)
    (xor (x.2.1.val.testBit 0) (s14g v x.1 x.2.1 i (v "cb" + v "rOff")))

/-- The add-back output label on any label (statements 5-7 through the readout). -/
noncomputable def s14gL (v : String → Nat) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1))
    (f : Nat → Bool) : Nat → Bool :=
  label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
    (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
      (v "ell" + 1) r.val f) (v "dim"))
    (result (v "ell") (v "modulus")
      (bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) (v "ell" + 1)))
    m.val

/-- One flag-corrected side on any label. -/
noncomputable def s14LabelL (v : String → Nat) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1))
    (f : Nat → Bool) : Nat → Bool :=
  update (s14gL v r m f) (fixup v + 1)
    (xor (m.val.testBit 0) (s14gL v r m f (v "cb" + v "rOff")))

theorem s14g_eq (v : String → Nat) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1))
    (i : Fin (2 ^ v "dim")) : s14g v r m i = s14gL v r m (labelOf (v "dim") i) := rfl

theorem s14Label_eq (v : String → Nat) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    s14Label v x i = s14LabelL v x.1 x.2.1 (labelOf (v "dim") i) := rfl

/-- The actual reverse step through its second flag correction. -/
noncomputable def step14Cmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (.useq (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (.useq (subCmd v) (mx1Cmd v)))
    (.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))))
    (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))

/-- The coefficient of a statement-14 pair: the lookup and subtraction output entry, both readout
weights and the relative phases. -/
noncomputable def s14Coeff (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (2 ^ (2 * v "w3")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let f := labelOf (v "dim")
  let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
    ReadoutGraphFamily.sign (v "ell" + 1) r.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
  rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) * (1 / 2 : ℂ) *
    (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)

/-- The weight of a statement-14 pair: its coefficient when the two saved readings agree. -/
noncomputable def s14Weight (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  if s14g v x.1 x.2.1 x.2.2.1 (v "cb" + v "rOff") =
      s14g v x.1 x.2.1 x.2.2.2 (v "cb" + v "rOff") then s14Coeff v aenv table S a lab x
  else 0

/-- The admission cells needed after statement 14. -/
def postCells (v : String → Nat) : List (Nat × Bool) :=
  rail0 v 0 ++ carryZ v ++ flagC v ++ ppZ v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++
    recRelH v

/-- The cells an admitted statement-4 output label keeps clean past the subtraction. -/
def extCells (v : String → Nat) : List (Nat × Bool) :=
  carryZ v ++ flagC v ++ recAB v ++ recFix v ++ (recsAfterAB v ++ ppZ v)

theorem extCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ extCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
    (recFix_fit v h)) (fit_app (recsAfterAB_fit v h) (ppZ_fit v h))

theorem laterCells_gt (v : String → Nat) (h : Layout v) :
    ∀ p ∈ recsAfterAB v, fixup v + 1 ≤ p.1 := by
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  intro p hp'
  simp only [recsAfterAB, recFix2, recL2, recCmp, recMx2, recRelL, recRelH, List.mem_append,
    List.mem_singleton, mem_zeroBandCells] at hp'
  rcases hp' with ((((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩ <;> dsimp only <;> omega

/-- A flag-corrected side of a label meeting the statement-4 cells meets the admission cells of
the rest of the step. -/
theorem s14_transfer (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (f : Nat → Bool) (hf : Meets (extCells v) f) :
    Meets (postCells v) (s14LabelL v r m f) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hflag : flag v = v "helpBase" + 3 * (v "ell" + 1) + 2 := rfl
  have hLext := extCells_fit v h
  have hLaterGt := laterCells_gt v h
  have inLater (p : Nat × Bool) (hp' : p ∈ recsAfterAB v) : p ∈ extCells v :=
    List.mem_append_right _ (List.mem_append_left _ hp')
  intro p hp'
  unfold s14LabelL
  have off (hin' : p ∈ extCells v)
      (hhelp : p.1 < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ p.1)
      (hband : p.1 < release v ∨ fixup v < p.1) (hn : p.1 ≠ fixup v + 1) :
      update (s14gL v r m f) (fixup v + 1)
        (xor (m.val.testBit 0) (s14gL v r m f (v "cb" + v "rOff"))) p.1 = p.2 := by
    rw [update_neq _ _ _ _ hn]
    exact (addback_readout_off v f r.val _ m.val p.1 (hLext p hin') hhelp hband).trans
      (hf p hin')
  simp only [postCells, List.mem_append] at hp'
  rcases hp' with (((((((hr0 | hcz) | hfl) | hpz) | hl2) | hcm) | hm2) | hrl) | hrh
  · obtain ⟨k, hk, rfl⟩ :=
      (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hr0
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    have := addback_helper v h f r.val
      (result (v "ell") (v "modulus")
      (bitWord (fun t ↦ f (v "helpBase" + (3 * t + 1))) (v "ell" + 1))) m.val k 0 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "helpBase" + 3 * k = v "helpBase" + (3 * k + 0) by omega]
    simpa using! this
  · obtain ⟨k, hk, rfl⟩ :=
      (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hcz
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    have := addback_helper v h f r.val
      (result (v "ell") (v "modulus")
      (bitWord (fun t ↦ f (v "helpBase" + (3 * t + 1))) (v "ell" + 1))) m.val k 2 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "helpBase" + 2 + 3 * k = v "helpBase" + (3 * k + 2) by omega]
    simpa using! this
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    exact (addback_flag_cells v h f r.val _ m.val).2.1
  · have hin' : p ∈ extCells v := List.mem_append_right _ (List.mem_append_right _ hpz)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
      (by dsimp only; omega)
  · have hl2' : p ∈ recsAfterAB v := by simp only [recsAfterAB, List.mem_append]; tauto
    have hin' := inLater p hl2'
    have hgt := hLaterGt p hl2'
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hl2
    dsimp only at hgt
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [recsAfterAB, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hcm
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [recsAfterAB, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm2
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [recsAfterAB, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrl
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [recsAfterAB, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrh
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++
    recSub v, lab x p.1 = p.2)

include h hv ht hpp hrec lookupRow subRow clean in
/-- The actual statement-4 output meets the extended cells, through the parsed lookup and
subtraction rows. -/
theorem step4_cells :
    satCells (v "dim") (extCells v)
      (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hLaterGt := laterCells_gt v h
  exact mx_lookup_subtraction_addback_clean_with_cells F c v h hv
    (recsAfterAB v ++ ppZ v)
    (fun p hp' ↦ by
      refine ⟨fit_app (recsAfterAB_fit v h) (ppZ_fit v h) p hp', ?_⟩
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
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  have hrho : rho x.2.2.1 x.2.2.2 ≠ 0 := by
    intro hz
    apply hw
    unfold s14Weight s14Coeff
    dsimp only
    split_ifs <;> simp [rho, hz]
  have hm := ReadoutGraphSupport.meets_of_satCells_entry (extCells v) (extCells_fit v h) rho
    (step4_cells F c v h hv aenv ht S a lab hpp hrec lookupRow subRow clean)
    x.2.2.1 x.2.2.2 hrho
  exact ⟨s14_transfer v h x.1 x.2.1 _ hm.1, s14_transfer v h x.1 x.2.1 _ hm.2⟩

end

#verify_clean s14_transfer
#verify_clean step4_cells
#verify_clean flag_meets

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets Supported)
open scoped BigOperators ComplexOrder

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
