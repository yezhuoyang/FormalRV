import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepCondCompare
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictReadout

/-!
# Fourth-loop step: second readout on the conditional branch

This module carries the fourth-loop step's second readout on the conditional branch, through its parsed row,
on a retained pair-sum marginal; its records are classical and each reading is a selected branch. `ReadoutAdm`
is the readout's admission, `readout2_pair` the parsed row on an admitted pair, `cond_readout_stage` one
outcome on the marginal, and `readout_classical_stage` the classical records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Supported marginal_stage evalLin)
open scoped BigOperators ComplexOrder

/-- The second lookup's table word at an address. -/
noncomputable def table2 (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
    (v "tOff" + 2 ^ (v "w4")) addr (2 ^ (v "w4"))

/-- The second readout's record base. -/
def rec2 (v : String → Nat) : Nat := mx2Base v

theorem rec2_ge (v : String → Nat) (h : Layout v) : v "cb" ≤ rec2 v := by
  unfold rec2
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  omega

/-- Admission to the second readout: fresh records, and rail 0 holds a table word at the
label's own address. -/
def ReadoutAdm (v : String → Nat) (tbl : Nat → Nat) (f : Nat → Bool) : Prop :=
  (∀ k < v "f" + 1, f (rec2 v + k) = false) ∧
    ∀ k < v "f" + 1, f (v "accBase" + 3 * k) =
      (tbl (bitWord (fun t ↦ f (v "addrBase" + t)) (v "w4"))).testBit k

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
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hr2 : v "cb" ≤ rec2 v := rec2_ge v h
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have haddr : bitWord (fun t ↦ f (v "addrBase" + t)) (v "w4") =
      bitWord (fun t ↦ f' (v "addrBase" + t)) (v "w4") :=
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
    let sgn := ReadoutGraphCaller.pairSign rv (fun z ↦ tbl (Loop4FirstReadoutGraph.address v z))
    let out := fun m : Nat ↦
      HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m
    RecordPartition.ClassicalOn (v "dim") (rec2 v) (v "f" + 1)
        (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) ∧
      ∀ m : Fin (2 ^ (v "f" + 1)),
        RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
            (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) =
          ((1 / 2 : ℂ) ^ (v "f" + 1) * (sgn m f * star (sgn m g))) •
            outerOf (v "dim") (out m.val f) (out m.val g) := by
  intro rv sgn out
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hr2 : v "cb" ≤ rec2 v := rec2_ge v h
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hcb : v "addrBase" ≤ rec2 v := by omega
  have hgeo := ReadoutGraphCells.absolute_geometry _ (mx_geometry v h (rec2 v) hcb hfit)
  have hbeta (u : Nat → Bool) : tbl (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical rv u)) =
      tbl (bitWord (fun t ↦ u (v "addrBase" + t)) (v "w4")) :=
    congrArg tbl (mx_retained_address v h (rec2 v) hr2 u)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v (rec2 v))
  have hrec : ∀ k < v "f" + 1, f (rec2 v + k) = false ∧ g (rec2 v + k) = false :=
    fun k hk ↦ ⟨hf.1 k hk, hg.1 k hk⟩
  have hword : ∀ k < v "f" + 1,
      f (v "accBase" + 3 * k) =
          (tbl (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical rv f))).testBit k ∧
        g (v "accBase" + 3 * k) =
          (tbl (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical rv g))).testBit k := by
    intro k hk
    rw [hbeta f, hbeta g]
    exact ⟨hf.2 k hk, hg.2 k hk⟩
  exact ⟨ReadoutGraphCaller.classical_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) rv hc rfl hgeo
      (Nat.zero_le _) (mx2Cmd v) rows (fun z ↦ tbl (Loop4FirstReadoutGraph.address v z)) f g hrec hword,
    fun m ↦ ReadoutGraphCaller.row_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) rv hc rfl hgeo
      (Nat.zero_le _) (mx2Cmd v) rows (fun z ↦ tbl (Loop4FirstReadoutGraph.address v z)) f g hrec hword m⟩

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
    (m : Fin (2 ^ (v "f" + 1))) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v))
    let sgn := ReadoutGraphCaller.pairSign rv (fun z ↦ tbl (Loop4FirstReadoutGraph.address v z)) m
    let out := HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m.val
    forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
        (c_eval (mx2Cmd v) sigma)) =
      forgetRest (v "dim") K (∑ x ∈ T,
        (w x * ((1 / 2 : ℂ) ^ (v "f" + 1) * (sgn (Fl x) * star (sgn (Gl x))))) •
          outerOf (v "dim") (out (Fl x)) (out (Gl x))) := by
  intro rv sgn out
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hr2 : v "cb" ≤ rec2 v := rec2_ge v h
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  have haddr (f f' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) :
      bitWord (fun t ↦ f (v "addrBase" + t)) (v "w4") =
        bitWord (fun t ↦ f' (v "addrBase" + t)) (v "w4") :=
    bitWord_congr _ _ _ (fun t ht ↦ hoff _ (by omega)
      (fun hm ↦ by have := (hK _ hm).1; omega))
  have hsgn (f f' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) :
      sgn f = sgn f' := by
    simp only [sgn, ReadoutGraphCaller.pairSign]
    rw [mx_retained_address v h (rec2 v) hr2 f, mx_retained_address v h (rec2 v) hr2 f',
      haddr f f' hoff]
  have stage := marginal_stage K [] hKdim (by simp) (ReadoutAdm v tbl)
    (readoutAdm_invariant v h tbl K hK)
    (selectLin (mx2Cmd v) (rec2 v) (v "f" + 1) m)
    (fun f g ↦ (1 / 2 : ℂ) ^ (v "f" + 1) * (sgn f * star (sgn g))) out
    (fun f _ q hq ↦ HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
      (fun k hk ↦ by have := (hK q hq).1; omega) (fun k hk ↦ by have := (hK q hq).2; omega))
    (fun f f' _ _ hoff q hq hr ↦ by
      show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m.val f q =
        HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m.val f' q
      by_cases hd : ∃ k < v "f" + 1, q = v "accBase" + 3 * k
      · obtain ⟨k, hk, rfl⟩ := hd
        have hsep : ∀ a b, a < v "f" + 1 → b < v "f" + 1 →
            v "accBase" + 3 * a ≠ rec2 v + b := fun a b _ _ ↦ by omega
        rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ f (by decide) hsep k hk,
          HoareXReadoutInstrument.branch_data _ _ _ _ _ f' (by decide) hsep k hk]
      by_cases hrc : ∃ k < v "f" + 1, q = rec2 v + k
      · obtain ⟨k, hk, rfl⟩ := hrc
        rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ f k hk,
          HoareXReadoutInstrument.branch_record _ _ _ _ _ f' k hk]
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f
          (fun k hk he ↦ hd ⟨k, hk, he⟩) (fun k hk he ↦ hrc ⟨k, hk, he⟩),
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ f'
          (fun k hk he ↦ hd ⟨k, hk, he⟩) (fun k hk he ↦ hrc ⟨k, hk, he⟩)]
      exact hoff q hq hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show (1 / 2 : ℂ) ^ (v "f" + 1) * (sgn f * star (sgn g)) =
        (1 / 2 : ℂ) ^ (v "f" + 1) * (sgn f' * star (sgn g'))
      rw [hsgn f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hsgn g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g hf hg ↦ by
      have hrow : RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
          (c_eval (mx2Cmd v) (outerOf (v "dim") f g)) =
          ((1 / 2 : ℂ) ^ (v "f" + 1) * (sgn f * star (sgn g))) •
            outerOf (v "dim") (out f) (out g) := (readout2_pair F c v h tbl rows f g hf hg).2 m
      show forgetRest (v "dim") ([] ++ K) (RecordPartition.branch (v "dim") (rec2 v)
        (v "f" + 1) m (c_eval (mx2Cmd v) (outerOf (v "dim") f g))) = _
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
      ∑ m, forgetRest (v "dim") K (RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m
        (c_eval (mx2Cmd v) sigma)) := by
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    evalLin (mx2Cmd v) - ∑ m, selectLin (mx2Cmd v) (rec2 v) (v "f" + 1) m
  have hD (x : DensityMat (v "dim")) : D x = c_eval (mx2Cmd v) x -
      ∑ m, RecordPartition.branch (v "dim") (rec2 v) (v "f" + 1) m (c_eval (mx2Cmd v) x) := by
    show evalLin (mx2Cmd v) x -
      (∑ m, selectLin (mx2Cmd v) (rec2 v) (v "f" + 1) m) x = _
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
    simpa using FormalRV.QParamSpec.BasisForget.forgetRest_smul (v "dim") K 0
      (0 : DensityMat (v "dim"))
  have hz : forgetRest (v "dim") K (D sigma) = 0 := by
    simpa only [List.nil_append, mul_zero, zero_smul, Finset.sum_const_zero, h0] using stage
  calc forgetRest (v "dim") K (c_eval (mx2Cmd v) sigma)
      = forgetRest (v "dim") K (D sigma + ∑ m, RecordPartition.branch (v "dim") (rec2 v)
          (v "f" + 1) m (c_eval (mx2Cmd v) sigma)) := by rw [hD, sub_add_cancel]
    _ = _ := by
      rw [FormalRV.QParamSpec.BasisForget.forgetRest_add, hz, zero_add]
      exact c_eval_finset_sum _ _ _

#verify_clean readoutAdm_invariant
#verify_clean readout2_pair
#verify_clean cond_readout_stage
#verify_clean readout_classical_stage

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
