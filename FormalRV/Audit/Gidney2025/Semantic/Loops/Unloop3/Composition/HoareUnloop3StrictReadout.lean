import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictPairs

/-!
# Strict reverse step: second readout, flag corrections and statement 14

This module covers the second readout and the flag corrections of the third loop's strict reverse step: one
readout outcome through its parsed row (`cond_readout_stage`), the classical records of that readout
(`readout_classical_stage`), the statement-14 label map (`s14Label`, `s14LabelL`, `step14Cmd`), and the
conditional arm on labels. `cond_after_flag` gives statement 15 at every outcome of the second readout, and
`cond_marginal` gives it as one retained marginal.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.ReadoutGraphCaller

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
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
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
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
  simpa only [List.nil_append] using stage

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
    rw [LinearMap.coeFn_sum, Finset.sum_apply]
    rfl
  have stage := marginal_stage K [] hKdim (by simp) (ReadoutAdm v tbl)
    (readoutAdm_invariant v h tbl K hK) D (fun _ _ ↦ (0 : ℂ)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [hD, sub_eq_zero.mpr (readout2_pair F c v h tbl rows f g hf hg).1, zero_smul])
    sigma hsigma T w Fl Gl hmeet he
  have h0 : forgetRest (v "dim") K (0 : DensityMat (v "dim")) = 0 := by
    simpa using forgetRest_smul (v "dim") K 0
      (0 : DensityMat (v "dim"))
  have hz : forgetRest (v "dim") K (D sigma) = 0 := by
    simpa only [List.nil_append, mul_zero, zero_smul, Finset.sum_const_zero, h0] using stage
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
open HoareTailRow (fit_app)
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
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩,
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

/-- The fresh input cells beyond the fixup slot. -/
def laterCells (v : String → Nat) : List (Nat × Bool) :=
  recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v

/-- The cells an admitted statement-4 output label keeps clean past the subtraction. -/
def extCells (v : String → Nat) : List (Nat × Bool) :=
  carryZ v ++ flagC v ++ recAB v ++ recFix v ++ (laterCells v ++ ppZ v)

theorem laterCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ laterCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (recFix2_fit v h) (recL2_fit v h))
    (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)

theorem extCells_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ extCells v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
    (recFix_fit v h)) (fit_app (laterCells_fit v h) (ppZ_fit v h))

theorem laterCells_gt (v : String → Nat) (h : Layout v) :
    ∀ p ∈ laterCells v, fixup v + 1 ≤ p.1 := by
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  intro p hp'
  simp only [laterCells, recFix2, recL2, recCmp, recMx2, recRelL, recRelH, List.mem_append,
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
  have inLater (p : Nat × Bool) (hp' : p ∈ laterCells v) : p ∈ extCells v :=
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
  · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hr0
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    have := addback_helper v h f r.val
      (result (v "ell") (v "modulus")
      (bitWord (fun t ↦ f (v "helpBase" + (3 * t + 1))) (v "ell" + 1))) m.val k 0 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "helpBase" + 3 * k = v "helpBase" + (3 * k + 0) by omega]
    simpa using this
  · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hcz
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    have := addback_helper v h f r.val
      (result (v "ell") (v "modulus")
      (bitWord (fun t ↦ f (v "helpBase" + (3 * t + 1))) (v "ell" + 1))) m.val k 2 hk
      (by decide)
    simp only [Nat.zero_testBit]
    rw [show v "helpBase" + 2 + 3 * k = v "helpBase" + (3 * k + 2) by omega]
    simpa using this
  · simp only [flagC, List.mem_singleton] at hfl
    subst hfl
    rw [update_neq _ _ _ _ (by dsimp only; omega)]
    exact (addback_flag_cells v h f r.val _ m.val).2.1
  · have hin' : p ∈ extCells v := List.mem_append_right _ (List.mem_append_right _ hpz)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
      (by dsimp only; omega)
  · have hl2' : p ∈ laterCells v := by simp only [laterCells, List.mem_append]; tauto
    have hin' := inLater p hl2'
    have hgt := hLaterGt p hl2'
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hl2
    dsimp only at hgt
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hcm
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm2
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrl
    exact off hin' (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
      (by dsimp only; omega)
  · have hin' := inLater p (by simp only [laterCells, List.mem_append]; tauto)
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
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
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
open HoareTailRow (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets Supported)
open scoped BigOperators ComplexOrder

/-- The second lookup's output label. -/
noncomputable def out2 (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  HoareLookupConsume.familyLabel false (lookup2Values v) (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical (lookup2Values v) f)

/-- The actual second lookup keeps an admitted label off its product band and target rail. -/
theorem out2_off (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
    (hf : Meets (postCells v) f) (q : Nat) (hq : q < v "dim")
    (hlo : v "ppBase" + 2 ^ (2 * v "w3") ≤ q ∨ q < v "ppBase")
    (hpos : ∀ j < v "ell" + 1, q ≠ v "helpBase" + 3 * j) : out2 v aenv f q = f q := by
  let lv := lookup2Values v
  let cb2 := release v + 3 * v "ell" + 3
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hfit2 : cb2 + lkRecords v ≤ v "dim" := by
    have hb := (geo v h).2.2.2.1
    dsimp only [cb2]
    unfold release lkRecords bandWidth at *
    omega
  have hcb2 : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := lookup_layout v h (v "tOff" + 2 ^ (2 * v "w3")) cb2 hcb2 hfit2
  have mem (L : List (Nat × Bool)) (hsub : ∀ p ∈ L, p ∈ postCells v) (p : Nat × Bool)
      (hp' : p ∈ L) : f p.1 = p.2 := hf p (hsub p hp')
  have hpp : ∀ j < 2 ^ lv "a", f (lv "ppBase" + j) = false := fun j hj ↦
    mem (ppZ v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)
  have hrec : ∀ j < HoareLookupWriters.records lv, f (lv "cb" + j) = false := fun j hj ↦
    mem (recL2 v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)
  exact HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec q hq
    (by change q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q; omega) hpos

/-- The actual second lookup's output of an admitted post-statement-14 label meets the strict
comparison cells, the second readout's admission, and keeps the product band and release
records clean. -/
theorem lookup2_output_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (f : Nat → Bool) (hf : Meets (postCells v) f) :
    let out := HoareLookupConsume.familyLabel false (lookup2Values v) (arrAt aenv "Tanf")
      (HoareLookupConsume.canonical (lookup2Values v) f)
    Meets (carryZ v ++ flagC v ++ recCmp v) out ∧ ReadoutAdm v (table2 v aenv) out ∧
      Meets (ppZ v ++ recRelL v ++ recRelH v) out := by
  intro out
  let lv := lookup2Values v
  let cb2 := release v + 3 * v "ell" + 3
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfit2 : cb2 + lkRecords v ≤ v "dim" := by
    have hb := (geo v h).2.2.2.1
    dsimp only [cb2]
    unfold release lkRecords bandWidth at *
    omega
  have hcb2 : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := lookup_layout v h (v "tOff" + 2 ^ (2 * v "w3")) cb2 hcb2 hfit2
  have mem (L : List (Nat × Bool)) (hsub : ∀ p ∈ L, p ∈ postCells v) (p : Nat × Bool)
      (hp' : p ∈ L) : f p.1 = p.2 := hf p (hsub p hp')
  have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (2 * v "w3") ≤ q ∨
      q < v "ppBase") (hpos : ∀ j < v "ell" + 1, q ≠ v "helpBase" + 3 * j) : out q = f q :=
    out2_off v h aenv f hf q hq hlo hpos
  have haddr : bitWord (fun t ↦ out (v "addrBase" + t)) (2 * v "w3") =
      bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3") :=
    bitWord_congr _ _ _ (fun t ht ↦ keep _ (by have := h.pp_dim; omega) (Or.inr (by omega))
      (fun j hj ↦ by omega))
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp'
    have hin : p ∈ postCells v := by
      simp only [postCells, List.mem_append] at hp' ⊢
      tauto
    have hq : p.1 < v "dim" :=
      fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recCmp_fit v h) p hp'
    have hpos : (v "ppBase" + 2 ^ (2 * v "w3") ≤ p.1 ∨ p.1 < v "ppBase") ∧
        ∀ j < v "ell" + 1, p.1 ≠ v "helpBase" + 3 * j := by
      simp only [carryZ, flagC, flag, recCmp, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
        mem_zeroBandCells, List.mem_singleton] at hp'
      rcases hp' with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, fun j hj ↦ by omega⟩
    rw [keep p.1 hq hpos.1 hpos.2]
    exact hf _ hin
  · intro k hk
    have hq : records v + 4 * v "ell" + 4 + k < v "dim" :=
      recMx2_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    change out (records v + 4 * v "ell" + 4 + k) = false
    rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
    exact mem (recMx2 v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
  · intro k hk
    rw [haddr]
    have e : out (v "helpBase" + 3 * k) =
        (xorNN (v "ell" + 1) (HoareLookupConsume.canonical lv f).2.2
          (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
            (v "tOff" + 2 ^ (2 * v "w3")) (HoareLookupConsume.canonical lv f).2.1
            (2 ^ (2 * v "w3")))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e, testBit_xorNN _ _ _ k hk]
    have hz : (HoareLookupConsume.canonical lv f).2.2.testBit k = false := by
      change (bitWord (fun j ↦ f (v "helpBase" + 3 * j)) (v "ell" + 1)).testBit k = false
      rw [testBit_bitWord _ _ _ hk]
      have := mem (rail0 v 0) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto)
        _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩)
      simpa [Nat.zero_testBit] using this
    rw [hz, Bool.false_xor]
    rfl
  · intro p hp'
    simp only [List.mem_append] at hp'
    rcases hp' with (hpz | hrl) | hrh
    · obtain ⟨j, hj, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
      exact HoareLookupWriters.label_pp lv _ _ _ j hj
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrl
      have hq := recRelL_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
      dsimp only at hq ⊢
      rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
      exact mem (recRelL v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrh
      have hq := recRelH_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
      dsimp only at hq ⊢
      rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
      exact mem (recRelH v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)

#verify_clean out2_off
#verify_clean lookup2_output_meets

/-- A record branch of one basis pair keeps it exactly when both labels read the branch. -/
theorem branch_outerOf {dim base width : Nat} (hb : base + width ≤ dim) (m : Fin (2 ^ width))
    (f g : Nat → Bool) :
    RecordPartition.branch dim base width m (outerOf dim f g) =
      (if ewWord base width f = m.val ∧ ewWord base width g = m.val then (1 : ℂ) else 0) •
        outerOf dim f g := by
  have e : RecordPartition.branch dim base width m (outerOf dim f g) =
      (RecordPartition.projector dim base width m * f_to_vec dim f) *
        (RecordPartition.projector dim base width m * f_to_vec dim g)ᴴ := by
    simp only [RecordPartition.branch, outerOf, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, RecordPartition.projector_basis hb, RecordPartition.projector_basis hb]
  unfold outerOf
  by_cases h1 : ewWord base width f = m.val <;> by_cases h2 : ewWord base width g = m.val <;>
    simp [h1, h2]

#verify_clean branch_outerOf

/-- Address-dependent admission to the second readout follows from a positive state's pair-sum
marginal, reusing the address-branch correlation argument. -/
theorem supported_readout (v : String → Nat) (h : Layout v) (tbl : Nat → Nat) (K : List Nat)
    (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v) (sigma : DensityMat (v "dim"))
    (hpos : sigma.PosSemidef) {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → ReadoutAdm v tbl (Fl x) ∧ ReadoutAdm v tbl (Gl x)) :
    Supported (ReadoutAdm v tbl) sigma := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hr2 : v "cb" ≤ rec2 v := by unfold rec2 records; omega
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hab : v "addrBase" + 2 * v "w3" ≤ v "dim" := by omega
  let L := fun m : Fin (2 ^ (2 * v "w3")) ↦
    zeroBandCells (rec2 v) (v "ell" + 1) ++ rail0 v (tbl m.val)
  have hL (m : Fin (2 ^ (2 * v "w3"))) : ∀ p ∈ L m, p.1 < v "dim" :=
    fit_app (fit_of_zeroBand v _ _ hfit) (rail0_fit v h _)
  intro i j hij
  have hc := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (2 * v "w3") hab K (fun q hq ↦ by have := hK q hq; omega)
    (by
      intro q hq w' hw'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw'
      have := List.mem_range.mp hk
      have := hK q hq
      omega) sigma _ hpos he L hL
    (by
      intro m p hp' q hq
      have := hK q hq
      simp only [L, List.mem_append, rail0, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega)
    (by
      intro m
      rw [RecordPartition.branch_sum]
      apply satCells_sum
      intro x hx
      rw [RecordPartition.branch_smul]
      by_cases hz : w x = 0
      · simp only [hz, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
      obtain ⟨hF, hG⟩ := hmeet x hx hz
      rw [branch_outerOf hab m (Fl x) (Gl x)]
      apply satCells_smul
      by_cases hmF : ewWord (v "addrBase") (2 * v "w3") (Fl x) = m.val
      · by_cases hmG : ewWord (v "addrBase") (2 * v "w3") (Gl x) = m.val
        · rw [if_pos ⟨hmF, hmG⟩, one_smul]
          have cellsOf (u : Nat → Bool) (hu : ReadoutAdm v tbl u)
              (hm : ewWord (v "addrBase") (2 * v "w3") u = m.val) : ∀ p ∈ L m, u p.1 = p.2 := by
            intro p hp'
            simp only [L, List.mem_append, rail0, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
            rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
            · exact hu.1 k hk
            · have := hu.2 k hk
              change _ = (tbl (ewWord (v "addrBase") (2 * v "w3") u)).testBit k at this
              rw [hm] at this
              exact this
          exact satCells_outerOf (L m) (hL m) _ _ (cellsOf _ hF hmF) (cellsOf _ hG hmG)
        · rw [if_neg (fun hc ↦ hmG hc.2), zero_smul]
          simp only [satCells, Matrix.mul_zero, Matrix.zero_mul]
      · rw [if_neg (fun hc ↦ hmF hc.1), zero_smul]
        simp only [satCells, Matrix.mul_zero, Matrix.zero_mul])
    i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") z), bitWord_lt _ _⟩,
        labelOf (v "dim") z p.1 = p.2) : ReadoutAdm v tbl (labelOf (v "dim") z) := by
    refine ⟨fun k hk ↦ hz _ (List.mem_append_left _ ((mem_zeroBandCells _ _ _).mpr
      ⟨k, hk, rfl⟩)), fun k hk ↦ ?_⟩
    exact hz _ (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))
  exact ⟨conv i hc.1, conv j hc.2⟩

#verify_clean supported_readout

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
open HoareTailRow (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets Supported)
open scoped BigOperators ComplexOrder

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
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))

include h hv ht hpp hrec hin lookupRow subRow hcAB hrAB callees in
/-- The actual reverse step through its second flag correction, as a retained pair sum at the
add-back record band. -/
theorem flag_marginal
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recFix2 v) ++
      recSub v, lab x p.1 = p.2) :
    forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell"))
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      forgetRest (v "dim")
        (HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell"))
        (∑ x : S14I v, s14Weight v aenv table S a lab x •
          outerOf (v "dim") (s14Label v x x.2.2.1) (s14Label v x x.2.2.2)) := by
  let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
  have hs := h.slot_above
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrsb : ∀ q ∈ rs, release v + 2 * v "ell" + 1 ≤ q ∧ q < release v + 3 * v "ell" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let q0 := v "cb" + v "rOff"
  have hflag : forgetRest (v "dim") rs (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      ∑ x : S14I v, s14Coeff v aenv table S a lab x • forgetRest (v "dim") rs
        (if s14g v x.1 x.2.1 x.2.2.1 q0 = s14g v x.1 x.2.1 x.2.2.2 q0 then
          outerOf (v "dim") (s14Label v x x.2.2.1) (s14Label v x x.2.2.2) else 0) :=
    flag_after_lookup_readout F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow
      clean cAB hcAB hrAB callees rs
      (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - (release v + 2 * v "ell" + 1), by omega, by omega⟩)
      (fun q hq ↦ by
        have := hrsb q hq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [flag, fixup]) <;>
          unfold release bandWidth at * <;> omega)
  rw [hflag]
  unfold forgetRest
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [c_eval_smul]
  unfold s14Weight
  by_cases hag : s14g v x.1 x.2.1 x.2.2.1 q0 = s14g v x.1 x.2.1 x.2.2.2 q0
  · simp only [q0] at hag
    simp only [q0, hag, if_true]
    rfl
  · have hz : c_eval (resetChain (v "dim") rs) (0 : DensityMat (v "dim")) = 0 := by
      simpa using forgetRest_smul (v "dim") rs 0
        (0 : DensityMat (v "dim"))
    simp only [q0] at hag
    simp only [q0, hag, if_false, zero_smul, hz, smul_zero]

include h hv ht hpp hrec hin lookupRow subRow hcAB hrAB callees in
/-- The actual reverse step through the selected reading of its conditional arm, up to the
second readout: statements 3-14, the parent's record projection, the second lookup and the strict
comparison block, as a retained pair sum admitted to the second readout. -/
theorem compare_after_flag
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
      recSub v, lab x p.1 = p.2)
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v))) :
    let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
    let R2 := HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (lookup2Values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
    let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
    let w3 := fun x : S14I v ↦
      w x * (sel (Fl x) * star (sel (Gl x))) * 1 * (sp (out (Fl x)) * star (sp (out (Gl x))))
    let sigma3 := c_eval (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v)))
      (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
        (recordProj (v "dim") (fixup v + 1) true
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) sigma3 =
        forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
          (∑ x : S14I v, w3 x • outerOf (v "dim") (out (Fl x)) (out (Gl x))) ∧
      Supported (ReadoutAdm v (table2 v aenv)) sigma3 ∧
      ∀ x : S14I v, w3 x ≠ 0 →
        ReadoutAdm v (table2 v aenv) (out (Fl x)) ∧ ReadoutAdm v (table2 v aenv) (out (Gl x)) := by
  intro rs R2 w Fl Gl out sel sp w3 sigma3
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hrsb : ∀ q ∈ rs, release v + 2 * v "ell" + 1 ≤ q ∧ q < release v + 3 * v "ell" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hR2b : ∀ q ∈ R2, release v + 3 * v "ell" + 3 ≤ q ∧
      q < release v + 3 * v "ell" + 3 + lkRecords v := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hcmpb : ∀ q ∈ cmpRecs v, records v + 3 * v "ell" + 3 ≤ q ∧
      q < records v + 3 * v "ell" + 3 + (v "ell" + 1) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let sigma := c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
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
  let sigma2 := c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3"))
    (release v + 3 * v "ell" + 3)) (recordProj (v "dim") (fixup v + 1) true sigma)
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
3-14, the parent's record projection, the second lookup, the strict comparison block and one
outcome of the second readout, each through its parsed row. -/
theorem readout2_after_flag
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
      recSub v, lab x p.1 = p.2)
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
    (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (m2 : Fin (2 ^ (v "ell" + 1))) :
    let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
    let R2 := HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (lookup2Values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
    let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
    let sgn := ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues
      (mxVal v (rec2 v))) (fun z ↦ table2 v aenv (mxAddress v z)) m2
    let rd := HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
        (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m2
          (c_eval (mx2Cmd v) (c_eval (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v)))
            (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3"))
              (release v + 3 * v "ell" + 3))
              (recordProj (v "dim") (fixup v + 1) true
                (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))))) =
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1 * (sp (out (Fl x)) * star (sp (out (Gl x)))) *
          ((1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn (out (Fl x)) * star (sgn (out (Gl x)))))) •
          outerOf (v "dim") (rd (out (Fl x))) (rd (out (Gl x)))) := by
  intro rs R2 w Fl Gl out sel sp sgn rd
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  obtain ⟨st2, hsupp3, hmeet3⟩ := compare_after_flag F c v h hv aenv ht S a lab table hpp hrec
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
#verify_clean compare_after_flag
#verify_clean readout2_after_flag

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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf proj_outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app)
open ReadoutGraphSupport (Meets Supported marginal_stage satCells_of_marginal
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- One outcome of the second readout after the unselected reading, as a linear map. -/
noncomputable def unselectedLin (v : String → Nat) (m : Fin (2 ^ (v "ell" + 1))) :
    DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") where
  toFun rho := RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
    (recordProj (v "dim") (fixup v + 1) false rho)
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
    ∀ q ∈ HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell"), p.1 ≠ q := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  intro p hp' q hq
  obtain ⟨j, hj, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
  simp only [postCells, rail0, carryZ, flagC, flag, ppZ, recL2, recCmp, recMx2, recRelL,
    recRelH, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp'
  rcases hp' with (((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
    dsimp only <;> omega

/-- The records forgotten through statement 15. -/
def condRecs (v : String → Nat) : List Nat :=
  cmpRecs v ++ (HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v) ++
    HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell"))

/-- The statement-15 marginal's index: a second-readout outcome with a statement-14 pair on the
selected reading, or a statement-14 pair on the unselected reading. -/
abbrev S15I (v : String → Nat) : Type := (Fin (2 ^ (v "ell" + 1)) × S14I v) ⊕ S14I v

/-- One side's label of the statement-15 marginal. -/
noncomputable def s15Label (v : String → Nat) (aenv : ArrEnv) (pick : S14I v → Nat → Bool) :
    S15I v → Nat → Bool :=
  Sum.elim (fun y ↦ HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1)
    y.1.val (out2 v aenv (pick y.2))) pick

/-- The statement-15 marginal's weight: the selected reading's projection, strict comparison
and readout factors, or the unselected reading's projection factor. -/
noncomputable def s15Weight (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat) {ι : Type}
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) : S15I v → ℂ :=
  let w := s14Weight v aenv table S a lab
  let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
  let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
  let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
  let uns := fun f : Nat → Bool ↦ if f (fixup v + 1) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
  let sgn := fun m : Fin (2 ^ (v "ell" + 1)) ↦ ReadoutGraphCaller.pairSign
    (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
    (fun z ↦ table2 v aenv (mxAddress v z)) m
  Sum.elim
    (fun y ↦ w y.2 * (sel (Fl y.2) * star (sel (Gl y.2))) * 1 *
      (sp (out2 v aenv (Fl y.2)) * star (sp (out2 v aenv (Gl y.2)))) *
      ((1 / 2 : ℂ) ^ (v "ell" + 1) *
        (sgn y.1 (out2 v aenv (Fl y.2)) * star (sgn y.1 (out2 v aenv (Gl y.2))))))
    (fun x ↦ w x * (uns (Fl x) * star (uns (Gl x))))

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
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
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

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees in
/-- The statement-14 output is supported on labels meeting the admission cells of the rest of
the step. -/
theorem step14_supported :
    Supported (Meets (postCells v)) (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) := by
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hpos : (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)).PosSemidef :=
    c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have hrsdim : ∀ q ∈ HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell"),
      q < v "dim" := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    have := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
    dsimp only at this; omega
  exact supported_of_satCells (postCells v) (postCells_fit v h) _
    (satCells_of_marginal _ hrsdim (postCells v) (postCells_fit v h) (postCells_rs v h) _ hpos
      Finset.univ _ _ _ hM (fun x _ hw ↦
        flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean x hw))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees in
/-- The unselected reading of statement 15, through statement 14: the parent's record
projection keeps each statement-14 pair with its projection factor. -/
theorem unselected_after_flag :
    let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let uns := fun f : Nat → Bool ↦ if f (fixup v + 1) = false then (1 : ℂ) else 0
    forgetRest (v "dim") (condRecs v)
        (recordProj (v "dim") (fixup v + 1) false
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) =
      forgetRest (v "dim") (condRecs v) (∑ x : S14I v,
        (w x * (uns (Fl x) * star (uns (Gl x)))) • outerOf (v "dim") (Fl x) (Gl x)) := by
  intro rs w Fl Gl uns
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hrsb : ∀ q ∈ rs, release v + 2 * v "ell" + 1 ≤ q ∧ q < release v + 3 * v "ell" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hq : fixup v + 1 < v "dim" := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hrsdim : ∀ q ∈ rs, q < v "dim" := fun q hq' ↦ by have := hrsb q hq'; omega
  have hqrs : fixup v + 1 ∉ rs := fun hm ↦ by have := hrsb _ hm; omega
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have stage := marginal_stage rs (cmpRecs v ++
      HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)) hrsdim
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
    (recordProj (v "dim") (fixup v + 1) false) (fun f g ↦ uns f * star (uns g)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq' hr ↦ hoff q hq' hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show uns f * star (uns g) = uns f' * star (uns g')
      have e1 : f (fixup v + 1) = f' (fixup v + 1) := (hoff _ hq hqrs).1
      have e2 : g (fixup v + 1) = g' (fixup v + 1) := (hoff _ hq hqrs).2
      simp only [uns, e1, e2])
    (fun f g _ _ ↦ by
      change forgetRest _ _ (BaseUCom.proj (fixup v + 1) (v "dim") false *
        outerOf (v "dim") f g * (BaseUCom.proj (fixup v + 1) (v "dim") false)ᴴ) = _
      rw [proj_outerOf (v "dim") _ hq false f g] <;> rfl)
    _ (step14_supported F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees) Finset.univ w Fl Gl
    (fun x _ hw ↦ flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
      x hw) hM
  simpa only [condRecs, List.append_assoc, id] using stage

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 in
/-- Statement 15 of the strict reverse step, through statement 14, at every outcome of its
second readout: the selected reading runs the parsed second lookup, strict comparison and
readout; the unselected reading passes unchanged with fresh readout records. -/
theorem cond_after_flag (m2 : Fin (2 ^ (v "ell" + 1))) :
    let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
    let R2 := HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)
    let w := s14Weight v aenv table S a lab
    let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
    let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
    let out := fun f ↦ HoareLookupConsume.familyLabel false (lookup2Values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
    let uns := fun f : Nat → Bool ↦ if f (fixup v + 1) = false then (1 : ℂ) else 0
    let reads := fun f : Nat → Bool ↦
      if ewWord (rec2 v) (v "ell" + 1) f = m2.val then (1 : ℂ) else 0
    let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
    let sgn := ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues
      (mxVal v (rec2 v))) (fun z ↦ table2 v aenv (mxAddress v z)) m2
    let rd := HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
    forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs))
        (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m2
          (c_eval (condCmd v aenv)
            (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))) =
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1 *
          (sp (out (Fl x)) * star (sp (out (Gl x)))) *
          ((1 / 2 : ℂ) ^ (v "ell" + 1) * (sgn (out (Fl x)) * star (sgn (out (Gl x)))))) •
          outerOf (v "dim") (rd (out (Fl x))) (rd (out (Gl x)))) +
      forgetRest (v "dim") (cmpRecs v ++ (R2 ++ rs)) (∑ x : S14I v,
        (w x * (uns (Fl x) * star (uns (Gl x)) * (reads (Fl x) * star (reads (Gl x))))) •
          outerOf (v "dim") (Fl x) (Gl x)) := by
  intro rs R2 w Fl Gl out sel uns reads sp sgn rd
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hrsb : ∀ q ∈ rs, release v + 2 * v "ell" + 1 ≤ q ∧ q < release v + 3 * v "ell" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let sigma := c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  -- Split the parent's record measurement into its two readings.
  have hsplit : RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m2
      (c_eval (condCmd v aenv) sigma) =
      RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m2
        (c_eval (mx2Cmd v) (c_eval (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v)))
          (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3"))
            (release v + 3 * v "ell" + 3)) (recordProj (v "dim") (fixup v + 1) true sigma)))) +
      unselectedLin v m2 sigma := by
    change RecordPartition.branch _ _ _ m2 (_ + _) = _
    simp only [RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
    rfl
  rw [hsplit, forgetRest_add]
  congr 1
  · exact readout2_after_flag F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow
      cAB hcAB hrAB callees clean lookupRow2 cmpRow mxRow2 m2
  -- The unselected reading: an exact projection stage on the statement-14 marginal.
  have hM := flag_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB
    hcAB hrAB callees (fun x hx p hp' ↦ clean x hx p (by
      simp only [laterCells, List.mem_append] at hp' ⊢
      tauto))
  have hq : fixup v + 1 < v "dim" := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hrsdim : ∀ q ∈ rs, q < v "dim" := fun q hq' ↦ by have := hrsb q hq'; omega
  have hqrs : fixup v + 1 ∉ rs := fun hm ↦ by have := hrsb _ hm; omega
  have hrec2 : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hword (u u' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ rs → u q = u' q) :
      ewWord (rec2 v) (v "ell" + 1) u = ewWord (rec2 v) (v "ell" + 1) u' :=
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
      have e1 : f (fixup v + 1) = f' (fixup v + 1) := (hoff _ hq hqrs).1
      have e2 : g (fixup v + 1) = g' (fixup v + 1) := (hoff _ hq hqrs).2
      simp only [uns, reads, e1, e2, hword f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hword g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g _ _ ↦ by
      change forgetRest _ _ (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m2
        (BaseUCom.proj (fixup v + 1) (v "dim") false * outerOf (v "dim") f g *
          (BaseUCom.proj (fixup v + 1) (v "dim") false)ᴴ)) = _
      rw [proj_outerOf (v "dim") _ hq false f g, RecordPartition.branch_smul,
        branch_outerOf hrec2 m2 f g, smul_smul]
      congr 2
      simp only [uns, reads, id]
      by_cases h1 : ewWord (rec2 v) (v "ell" + 1) f = m2.val <;>
        by_cases h2 : ewWord (rec2 v) (v "ell" + 1) g = m2.val <;> simp [h1, h2])
    sigma (step14_supported F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees) Finset.univ w Fl Gl
    (fun x _ hw ↦ flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
      x hw) hM
  simpa only [List.append_assoc, id] using stage

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 in
/-- Statement 15 of the strict reverse step, through statement 14, as one retained marginal:
the parsed second readout's classical records sum its outcomes on the selected reading, and the
unselected reading keeps its statement-14 pairs. -/
theorem cond_marginal :
    forgetRest (v "dim") (condRecs v)
        (c_eval (condCmd v aenv) (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) =
      forgetRest (v "dim") (condRecs v) (∑ y : S15I v, s15Weight v aenv table S a lab y •
        outerOf (v "dim") (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y)
          (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y)) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  let K := condRecs v
  let W := s15Weight v aenv table S a lab
  let Lf := s15Label v aenv (fun x ↦ s14Label v x x.2.2.1)
  let Lg := s15Label v aenv (fun x ↦ s14Label v x x.2.2.2)
  let Sel := fun m : Fin (2 ^ (v "ell" + 1)) ↦ ∑ x : S14I v,
    W (Sum.inl (m, x)) • outerOf (v "dim") (Lf (Sum.inl (m, x))) (Lg (Sum.inl (m, x)))
  let Uns := ∑ x : S14I v, W (Sum.inr x) • outerOf (v "dim") (Lf (Sum.inr x)) (Lg (Sum.inr x))
  let sigma3 := c_eval (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v)))
    (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
      (recordProj (v "dim") (fixup v + 1) true
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))
  have hsplit : c_eval (condCmd v aenv)
      (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) =
      c_eval (mx2Cmd v) sigma3 + recordProj (v "dim") (fixup v + 1) false
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)) := by
    change _ + _ = _
    rfl
  obtain ⟨st2, hsupp3, hmeet3⟩ := compare_after_flag F c v h hv aenv ht S a lab table hpp hrec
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
      ∑ m, forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m
        (c_eval (mx2Cmd v) sigma3)) :=
    readout_classical_stage F c v h (table2 v aenv) mxRow2 K hK _ hsupp3 Finset.univ _
      (fun x ↦ out2 v aenv (s14Label v x x.2.2.1)) (fun x ↦ out2 v aenv (s14Label v x x.2.2.2))
      (fun x _ hz ↦ hmeet3 x hz) st2
  have hsel (m : Fin (2 ^ (v "ell" + 1))) : forgetRest (v "dim") K
      (RecordPartition.branch (v "dim") (rec2 v) (v "ell" + 1) m (c_eval (mx2Cmd v) sigma3)) =
      forgetRest (v "dim") K (Sel m) :=
    readout2_after_flag F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow cAB hcAB
      hrAB callees clean lookupRow2 cmpRow mxRow2 m
  have hun : forgetRest (v "dim") K (recordProj (v "dim") (fixup v + 1) false
      (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) = forgetRest (v "dim") K Uns :=
    unselected_after_flag F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
      cAB hcAB hrAB callees
  have hsum : forgetRest (v "dim") K (∑ m, Sel m) = ∑ m, forgetRest (v "dim") K (Sel m) :=
    c_eval_finset_sum _ _ _
  calc forgetRest (v "dim") K (c_eval (condCmd v aenv)
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))
      = forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma3) + forgetRest (v "dim") K
          (recordProj (v "dim") (fixup v + 1) false
            (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))) := by
        rw [hsplit, forgetRest_add]
    _ = (∑ m, forgetRest (v "dim") K (Sel m)) + forgetRest (v "dim") K Uns := by
        rw [hcl, hun]
        congr 1
        exact Finset.sum_congr rfl (fun m _ ↦ hsel m)
    _ = _ := by
        rw [Fintype.sum_sum_type, forgetRest_add,
          Fintype.sum_prod_type, ← hsum]

end

#verify_clean postCells_fit
#verify_clean postCells_rs
#verify_clean step14_supported
#verify_clean unselected_after_flag
#verify_clean cond_after_flag
#verify_clean cond_marginal

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
