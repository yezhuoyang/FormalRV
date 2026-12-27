import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTripStep
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterCoherent

/-!
# Swap and X readout at the end of a coherent gLoop3 trip

This module proves the end of a coherent `gLoop3` trip. The swap's parsed row exchanges the residue lane and
the helper's rail 1 (the old residue moves to the rail, the new one to the lane; `swap_label`); the X
readout's parsed row then writes the rail's readings to the trip's records with the old residue's signs and
clears the rail (`mx_label`). `round_stage` takes the trip family after its last step to the next trip's
family, from the swap's and the readout's parsed rows alone.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open ReadoutGraphSupport (Meets)
open HoareUnloop3Coherent (piS swT SwapT)

/-! ### The swap -/

theorem swapT_of (v : String → Nat) (h : HoareLoop3Layout.Layout v) : SwapT v := by
  have t := FormalRV.Audit.HoareSwapFullRow.swap_testBit (HoareLoop3RoundCalls.swapValues v)
    (HoareLoop3RoundCalls.swap_geometry v h)
  exact ⟨fun z i hi ↦ (t z).1 i hi, fun z i hi ↦ (t z).2.1 i hi,
    fun z q h1 h2 ↦ (t z).2.2 q ⟨h1, h2⟩⟩

/-- The swap's parsed row on a pair of labels. -/
theorem swap_pair (c : Ctx) (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (f g : Nat → Bool) :
    c_eval (FormalRV.Audit.HoareSwapContracts.command (HoareLoop3RoundCalls.swapValues v))
        (outerOf (v "dim") f g) = outerOf (v "dim") (piS v f) (piS v g) := by
  have rS := FormalRV.Audit.HoareSwapFullRow.row_pairAction 0 c
    (HoareLoop3RoundCalls.swapValues v)
    (FormalRV.Audit.HoareSwapContracts.command (HoareLoop3RoundCalls.swapValues v))
    (HoareLoop3RoundCalls.swap_geometry v h) (FormalRV.Audit.HoareSwapFullRow.block 0 c _)
  have hw (u : Nat → Bool) : f_to_vec (v "dim") u =
      GEWordContract.word (v "dim") (bitWord u (v "dim")) := by
    unfold GEWordContract.word
    exact f_to_vec_congr _ _ _ (fun q hq ↦ (testBit_bitWord u _ q hq).symm)
  unfold outerOf
  rw [hw f, hw g]
  exact rS _ _ (bitWord_lt _ _) (bitWord_lt _ _)

section swapmaps
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem piS_res (f : Nat → Bool) (i : Nat) (hi : i < v "ell" + 1) :
    piS v f (v "resBase" + 1 + 3 * i) = f (v "helpBase" + 1 + 3 * i) := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e9 := h.product_fit; have hpw := Nat.two_pow_pos (2 * v "w3")
  unfold piS
  rw [(swapT_of v h).res _ i hi, testBit_bitWord _ _ _ (by omega)]

theorem piS_help (f : Nat → Bool) (i : Nat) (hi : i < v "ell" + 1) :
    piS v f (v "helpBase" + 1 + 3 * i) = f (v "resBase" + 1 + 3 * i) := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e9 := h.product_fit; have hpw := Nat.two_pow_pos (2 * v "w3")
  unfold piS
  rw [(swapT_of v h).help _ i hi, testBit_bitWord _ _ _ (by omega)]

theorem piS_off (f : Nat → Bool) (q : Nat) (hq : q < v "dim")
    (h1 : ∀ i < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * i)
    (h2 : ∀ i < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * i) : piS v f q = f q := by
  unfold piS
  rw [(swapT_of v h).off _ q h1 h2, testBit_bitWord _ _ _ hq]

end swapmaps

#verify_clean swapT_of
#verify_clean swap_pair
#verify_clean piS_res
#verify_clean piS_help
#verify_clean piS_off

/-! ### The swapped trip label -/

/-- The label after the swap: the old residue on rail 1, the new residue on the lane. -/
noncomputable def labSw (T : Tables) (v : String → Nat) (u M z d : Nat) : Nat → Bool :=
  writeBits (recW v u (v "W3b")) M
    (writeBits (rail1W v) (residue T v u d) (labR v (residue T v (u + 1) d) z d))

section swaplabel
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The swap moves the last step's label to the swapped label. -/
theorem swap_label (u M z d : Nat) (hu : u < v "W3a" - 2) (q : Nat) (hq : q < v "dim") :
    piS v (labAt T v u (v "W3b") M z d) q = labSw T v u M z d q := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hfin := HoareLoop3RoundFamily.final_accumulator F c v hv hold T hT u d
  have hlow (q' : Nat) (hq' : q' < v "cb") : q' ∉ recW v u (v "W3b") :=
    low_notMem_recW v h u (v "W3b") q' hu le_rfl hq'
  by_cases c1 : ∃ i < v "ell" + 1, q = v "resBase" + 1 + 3 * i
  · obtain ⟨i, hi, rfl⟩ := c1
    rw [piS_res v h _ i hi]
    unfold labAt labSw
    rw [writeBits_notMem _ _ _ _ (hlow _ (by omega)), writeBits_notMem _ _ _ _ (hlow _ (by omega)),
      rail1W, HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩, hfin]
    congr 1; omega
  by_cases c2 : ∃ i < v "ell" + 1, q = v "helpBase" + 1 + 3 * i
  · obtain ⟨i, hi, rfl⟩ := c2
    rw [piS_help v h _ i hi]
    unfold labAt labSw
    rw [writeBits_notMem _ _ _ _ (hlow _ (by omega)), writeBits_notMem _ _ _ _ (hlow _ (by omega)),
      rail1W, HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega),
      HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩, labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  push Not at c1 c2
  rw [piS_off v h _ q hq c1 c2]
  unfold labAt labSw
  apply FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.writeBits_congr_at
  rw [rail1W, HoareConstAddCoherent.writeBits_ite3, HoareConstAddCoherent.writeBits_ite3, labR,
    labR, HoareConstAddCoherent.writeBits_ite3, HoareConstAddCoherent.writeBits_ite3]
  have n1 : ¬ (v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0) := fun ⟨a1, a2, a3⟩ ↦
    c2 ((q - (v "helpBase" + 1)) / 3) (by omega) (by omega)
  have n2 : ¬ (v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "resBase" + 1)) % 3 = 0) := fun ⟨a1, a2, a3⟩ ↦
    c1 ((q - (v "resBase" + 1)) / 3) (by omega) (by omega)
  rw [ite_eq_right n1, ite_eq_right n1, ite_eq_right n2, ite_eq_right n2]

end swaplabel

#verify_clean swap_label

/-! ### The X readout on the swapped label -/

/-- The readout's call values at trip `u`. -/
abbrev rdV (v : String → Nat) (u : Nat) : String → Nat :=
  HoareLoop3CleanupLabels.readValues (HoareLoop3CleanupScope.values v) (u + 2)

/-- The readout's rail word: trip `u`'s residue of the exponent the canonical label holds. -/
noncomputable def betaU (T : Tables) (v : String → Nat) (u : Nat) (z : Nat) : Nat :=
  residue T v u (bitWord (fun k ↦ z.testBit (v "dlogBase" + 1 + 3 * k)) (v "W3a" * v "w3"))

section readout
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem canon_dlog (u : Nat) (hu : u < v "W3a" - 2) (f : Nat → Bool) (i : Nat)
    (hi : i < v "W3a" * v "w3") :
    (ReadoutGraphCaller.canonical (rdV v u) f).testBit (v "dlogBase" + 1 + 3 * i) =
      f (v "dlogBase" + 1 + 3 * i) := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e4 := h.helper_address; have e5 := h.address_product; have e9 := h.product_fit
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hrg := HoareLoop3RoundCalls.record_geometry v h (u + 2) (by omega) (by omega)
  unfold ReadoutGraphCaller.canonical
  rw [testBit_bitWord _ _ _ (by change _ < v "dim"; omega)]
  apply HoareXReadoutInstrument.branch_off
  · intro k hk
    change k < v "ell" + 1 at hk
    change _ ≠ v "helpBase" + 1 + 3 * k
    omega
  · intro k hk
    change k < v "ell" + 1 at hk
    change _ ≠ HoareLoop3RoundCalls.recordBase v (u + 2) + k
    omega

theorem beta_congr (T : Tables) (u : Nat) (hu : u < v "W3a" - 2) (f f' : Nat → Bool)
    (hff : ∀ q < v "cb", f q = f' q) :
    betaU T v u (ReadoutGraphCaller.canonical (rdV v u) f) =
      betaU T v u (ReadoutGraphCaller.canonical (rdV v u) f') := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  unfold betaU
  congr 1
  apply FormalRV.QParamSpec.Hoare.bitWord_congr
  intro i hi
  rw [canon_dlog v h u hu f i hi, canon_dlog v h u hu f' i hi, hff _ (by omega)]

end readout

section mxlabel
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

theorem labSw_rail (u M z d : Nat) (hu : u < v "W3a" - 2) (b : Nat) (hb : b < v "ell" + 1) :
    labSw T v u M z d (v "helpBase" + 1 + 3 * b) = (residue T v u d).testBit b := by
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  unfold labSw
  rw [writeBits_notMem _ _ _ _ (low_notMem_recW v h u (v "W3b") _ hu le_rfl (by omega)), rail1W,
    HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩]
  congr 1; omega

/-- The swapped label meets the readout's admission with rail word `betaU`. -/
theorem mx_adm (u M z d : Nat) (hu : u < v "W3a" - 2) (hd : d < 2 ^ (v "W3a" * v "w3")) :
    MxAdm (rdV v u) (betaU T v u) (labSw T v u M z d) := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent
  have hrg := HoareLoop3RoundCalls.record_geometry v h (u + 2) (by omega) (by omega)
  have hsp := span_eq v h
  have hmono : HoareLoop3Layout.stepBase v (u + 2) 0 ≤
      HoareLoop3RoundCalls.recordBase v (u + 2) := by
    unfold HoareLoop3RoundCalls.recordBase HoareLoop3Layout.stepBase; omega
  have hlow (q' : Nat) (hq' : q' < v "cb") : q' ∉ recW v u (v "W3b") :=
    low_notMem_recW v h u (v "W3b") q' hu le_rfl hq'
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · change k < v "ell" + 1 at hk
    change labSw T v u M z d (HoareLoop3RoundCalls.recordBase v (u + 2) + k) = false
    unfold labSw
    rw [writeBits_notMem _ _ _ _ (fun hm ↦ by
        rcases recW_where v h u (v "W3b") hu le_rfl _ hm with h1 | h1 <;> omega),
      rail1W, HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · change k < v "ell" + 1 at hk
    change labSw T v u M z d (v "helpBase" + 1 + 3 * k) = _
    rw [labSw_rail F c v hv h aenv ht T hT hold u M z d hu k hk]
    congr 1
    unfold betaU
    congr 1
    symm
    apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ hd).mpr
    intro i hi
    rw [canon_dlog v h u hu _ i hi]
    unfold labSw
    rw [writeBits_notMem _ _ _ _ (hlow _ (by omega)), rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    have hq : v "dlogBase" + 1 + 3 * i < v "dim" := by have := h.product_fit; omega
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1; omega

/-- The readout's branch at reading `m` moves the swapped label to the next trip's label. -/
theorem mx_label (u M m z d : Nat) (hu : u < v "W3a" - 2)
    (hM : M < 2 ^ (recW v u (v "W3b")).length) (q : Nat) :
    HoareXReadoutInstrument.branch (v "helpBase" + 1) 3
        (HoareLoop3RoundCalls.recordBase v (u + 2)) (v "ell" + 1) m (labSw T v u M z d) q =
      labAt T v (u + 1) 0 (M + 2 ^ (recW v u (v "W3b")).length * m) z d q := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hrg := HoareLoop3RoundCalls.record_geometry v h (u + 2) (by omega) (by omega)
  have htr : recW v (u + 1) 0 = recW v u (v "W3b") ++ mxW v (u + 2) := by
    simp [recW, tripsW, slotsW, List.append_assoc]
  have hlow (q' : Nat) (hq' : q' < v "cb") : q' ∉ recW v u (v "W3b") :=
    low_notMem_recW v h u (v "W3b") q' hu le_rfl hq'
  unfold labAt
  rw [htr, writeBits_append, FormalRV.Audit.Gidney2025.HoareCompareCoherent.pack_shr _ _ _ hM,
    writeBits_bits_congr _ _ M _ (fun t ht ↦ key_low _ _ _ _ hM ht),
    HoareLoop3A2InnerInvariant.accumulator_zero]
  by_cases hr : ∃ k < v "ell" + 1, q = HoareLoop3RoundCalls.recordBase v (u + 2) + k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk, mxW,
      HoareConstAddCoherent.writeBits_ite1, ite_eq_left ⟨by omega, by omega⟩]
    congr 1; omega
  by_cases hd : ∃ k < v "ell" + 1, q = v "helpBase" + 1 + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by norm_num)
        (fun a b ha hb ↦ by omega) k hk, mxW,
      HoareConstAddCoherent.writeBits_ite1, ite_eq_right (by omega),
      writeBits_notMem _ _ _ _ (hlow _ (by omega)), rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩,
      Nat.zero_testBit]
  push Not at hr hd
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr, mxW,
    HoareConstAddCoherent.writeBits_ite1,
    ite_eq_right (fun ⟨a1, a2⟩ ↦ hr (q - HoareLoop3RoundCalls.recordBase v (u + 2)) (by omega)
      (by omega))]
  unfold labSw
  apply FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.writeBits_congr_at
  have n1 : ¬ (v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0) := fun ⟨a1, a2, a3⟩ ↦
    hd ((q - (v "helpBase" + 1)) / 3) (by omega) (by omega)
  rw [rail1W, HoareConstAddCoherent.writeBits_ite3, HoareConstAddCoherent.writeBits_ite3,
    ite_eq_right n1, ite_eq_right n1]

end mxlabel

#verify_clean canon_dlog
#verify_clean beta_congr
#verify_clean labSw_rail
#verify_clean mx_adm
#verify_clean mx_label

/-! ### The trip's swap and readout as two stages -/

theorem tripsW_lt_dim (v : String → Nat) (h : HoareLoop3Layout.Layout v) (u : Nat)
    (hu : u ≤ v "W3a" - 2) : ∀ w ∈ tripsW v u, w < v "dim" := by
  intro w hw
  rw [mem_tripsW] at hw
  have hd := h.records_fit; have hl := h.local_fit
  rcases hw with ⟨u', hu', k', hk', rfl⟩ | ⟨u', hu', b, hb, rfl⟩
  · exact lt_of_lt_of_le
      (HoareLoop3Layout.step_records v h (u' + 2) k' (by omega) (by omega) hk').2.2.2 hd
  · have hrg := HoareLoop3RoundCalls.record_geometry v h (u' + 2) (by omega) (by omega)
    omega

#verify_clean tripsW_lt_dim

section round
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The swap and the readout of trip `u`: the family after the trip's last step goes to the
next trip's family, from the swap's and the readout's parsed rows alone. -/
theorem round_stage (u : Nat) (hu : u < v "W3a" - 2) (B : List Nat)
    (hB : BandOK v u (v "W3b") B) (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v u (v "W3b")) B (S0 v) (tripAmp T v (recW v u (v "W3b")).length a)
      (tripLab T v u (v "W3b")) rho) :
    BrInv (recW v (u + 1) 0) B (S0 v) (tripAmp T v (recW v (u + 1) 0).length a)
        (tripLab T v (u + 1) 0) (c_eval (HoareLoop3RoundCalls.command v (u + 2)) rho) ∧
      BandOK v (u + 1) 0 B := by
  have e1 := h.dlog_residue; have e3 := h.residue_helper; have e4 := h.helper_address
  have e5 := h.address_product; have e6 := h.product_records; have e9 := h.product_fit
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent; have hlf := h.local_fit; have hrf := h.records_fit
  have hrg := HoareLoop3RoundCalls.record_geometry v h (u + 2) (by omega) (by omega)
  have hrb : HoareLoop3RoundCalls.recordBase v (u + 2) =
      HoareLoop3Layout.stepBase v (u + 2) (v "W3b") := rfl
  have hmono : HoareLoop3Layout.stepBase v (u + 2) 0 ≤
      HoareLoop3RoundCalls.recordBase v (u + 2) := by
    unfold HoareLoop3RoundCalls.recordBase HoareLoop3Layout.stepBase; omega
  have hWd := recW_lt_dim v h u (v "W3b") hu le_rfl
  have hBd : ∀ w ∈ B, w < v "dim" := fun w hw ↦ by
    have := hB w hw; omega
  have hWcb : ∀ w ∈ recW v u (v "W3b"), v "cb" ≤ w ∧
      (w < HoareLoop3RoundCalls.recordBase v (u + 2) ∨
        HoareLoop3RoundCalls.recordBase v (u + 2) + (v "ell" + 1) ≤ w) := by
    intro w hw
    have hl : v "cb" ≤ HoareLoop3Layout.localEnd v := by
      unfold HoareLoop3Layout.localEnd; omega
    rcases recW_where v h u (v "W3b") hu le_rfl w hw with h1 | h1 <;> omega
  have hnil : ∀ w ∈ ([] : List Nat), w < v "dim" := fun w hw ↦ absurd hw List.not_mem_nil
  have hdnil : ∀ w ∈ ([] : List Nat), ∀ q ∈ recW v u (v "W3b"), q ≠ w :=
    fun w hw ↦ absurd hw List.not_mem_nil
  -- the swap
  have I1 := stage_plain (recW v u (v "W3b")) B [] hWd hBd hnil
    (fun w hw q hq he ↦ (hB w hw).2.2 (he ▸ hq)) hdnil (S0 v) _ _ rho I (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (FormalRV.Audit.HoareSwapContracts.command (HoareLoop3RoundCalls.swapValues v))
    (fun _ ↦ 1) (piS v)
    (fun f _ w hw ↦ by
      have := hB w hw
      exact piS_off v h f w (hBd w hw) (fun i hi ↦ by omega) (fun i hi ↦ by omega))
    (fun f _ w hw ↦ by
      have := hWcb w hw
      exact piS_off v h f w (hWd w hw) (fun i hi ↦ by omega) (fun i hi ↦ by omega))
    (fun f f' _ _ hag w hw hwB ↦ by
      have offB (q : Nat) (hq : q < v "cb") : f q = f' q :=
        hag q (by omega) (fun hqB ↦ by have := hB q hqB; omega)
      by_cases c1 : ∃ i < v "ell" + 1, w = v "resBase" + 1 + 3 * i
      · obtain ⟨i, hi, rfl⟩ := c1
        rw [piS_res v h f i hi, piS_res v h f' i hi, offB _ (by omega)]
      by_cases c2 : ∃ i < v "ell" + 1, w = v "helpBase" + 1 + 3 * i
      · obtain ⟨i, hi, rfl⟩ := c2
        rw [piS_help v h f i hi, piS_help v h f' i hi, offB _ (by omega)]
      push Not at c1 c2
      rw [piS_off v h f w hw c1 c2, piS_off v h f' w hw c1 c2]
      exact hag w hw hwB)
    (fun _ _ _ _ _ ↦ rfl)
    (fun f g _ _ ↦ by
      rw [star_one, mul_one, one_smul]
      exact congrArg (forgetRest (v "dim") ([] ++ B)) (swap_pair c v h f g))
  have I1' : BrInv (recW v u (v "W3b")) B (S0 v) (tripAmp T v (recW v u (v "W3b")).length a)
      (fun M x ↦ labSw T v u M x.1 x.2)
      (c_eval (FormalRV.Audit.HoareSwapContracts.command (HoareLoop3RoundCalls.swapValues v))
        rho) :=
    brInv_congr I1 hWd (fun m _ x _ ↦ mul_one _)
      (fun m _ x _ q hq ↦ swap_label F c v hv h aenv ht T hT hold u m x.1 x.2 hu q hq)
  -- the readout
  have hc := HoareLoop3OuterBound.read_context_values c v (u + 2)
  have hrd : (HoareLoop3OuterBound.readContext c v (u + 2)).recBase = rdV v u "top" := rfl
  have hgd : HoareReadoutContracts.Geometry (rdV v u) :=
    HoareLoop3CleanupLabels.read_geometry (HoareLoop3CleanupScope.values v)
      (HoareLoop3CleanupScope.layout v h) (u + 2) (by omega) (show u + 2 < v "W3a" by omega)
  have htd : rdV v u "top" ≤ rdV v u "cb" := hrg.1
  have hNm : ∀ w, w ∈ mxW v (u + 2) ↔ HoareLoop3RoundCalls.recordBase v (u + 2) ≤ w ∧
      w < HoareLoop3RoundCalls.recordBase v (u + 2) + (v "ell" + 1) := fun w ↦
    FormalRV.QParamSpec.BasisRail.mem_stride1 _ _ _
  have hNlen : (mxW v (u + 2)).length = v "ell" + 1 := by simp [mxW, strideWires]
  have hdnilN : ∀ w ∈ ([] : List Nat), ∀ q ∈ mxW v (u + 2), q ≠ w :=
    fun w hw ↦ absurd hw List.not_mem_nil
  have I2 := stage_branch (recW v u (v "W3b")) B [] (mxW v (u + 2)) hWd hBd hnil
    (fun w hw ↦ by have := (hNm w).mp hw; omega)
    (fun w hw q hq he ↦ (hB w hw).2.2 (he ▸ hq)) hdnil
    (fun w hw q hq ↦ by have := hB w hw; have := (hNm q).mp hq; omega) hdnilN
    (S0 v) _ _ _ I1' (MxAdm (rdV v u) (betaU T v u))
    (fun f f' hag hf ↦ by
      have offB (q : Nat) (hq : q < v "cb") : f q = f' q :=
        hag q (by omega) (fun hqB ↦ by have := hB q hqB; omega)
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · change k < v "ell" + 1 at hk
        change f' (HoareLoop3RoundCalls.recordBase v (u + 2) + k) = false
        rw [← hag _ (by omega) (fun hqB ↦ by have := hB _ hqB; omega)]
        exact hf.1 k hk
      · change k < v "ell" + 1 at hk
        change f' (v "helpBase" + 1 + 3 * k) = _
        rw [← offB _ (by omega), ← beta_congr v h T u hu f f' offB]
        exact hf.2 k hk)
    (fun m _ x hx ↦ mx_adm F c v hv h aenv ht T hT hold u m x.1 x.2 hu
      (Finset.mem_range.mp (Finset.mem_product.mp hx).2))
    (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
      (HoareLoop3RoundCalls.recordBase v (u + 2)) (v "ell" + 1))
    (fun k f ↦ mxPhi (v "helpBase" + 1) 3 (v "ell" + 1) k f)
    (fun k f ↦ HoareXReadoutInstrument.branch (v "helpBase" + 1) 3
      (HoareLoop3RoundCalls.recordBase v (u + 2)) (v "ell" + 1) k f)
    (fun k f _ w hw ↦ by
      have := hB w hw
      exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
    (fun k f _ w hw ↦ by
      have := hWcb w hw
      exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
    (fun k hk f _ ↦ keyL_branch _ _ _ _ _ (by rw [hNlen] at hk; exact hk) f)
    (fun k f f' _ _ hag w hw hwB ↦ by
      dsimp only
      by_cases hr : ∃ i < v "ell" + 1, w = HoareLoop3RoundCalls.recordBase v (u + 2) + i
      · obtain ⟨i, hi, rfl⟩ := hr
        rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ i hi,
          HoareXReadoutInstrument.branch_record _ _ _ _ _ _ i hi]
      by_cases hd : ∃ i < v "ell" + 1, w = v "helpBase" + 1 + 3 * i
      · obtain ⟨i, hi, rfl⟩ := hd
        rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by norm_num)
            (fun a b ha hb ↦ by omega) i hi,
          HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by norm_num)
            (fun a b ha hb ↦ by omega) i hi]
      push Not at hr hd
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr,
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr]
      exact hag w hw hwB)
    (fun k f f' _ _ hag ↦ by
      dsimp only
      unfold mxPhi HoareXReadoutInstrument.phase
      congr 1
      refine Finset.prod_congr rfl (fun b hb ↦ ?_)
      have hb' := Finset.mem_range.mp hb
      rw [hag _ (by omega) (fun hqB ↦ by have := hB _ hqB; omega)])
    (fun f g hf hg ↦ mx_classical F (HoareLoop3OuterBound.readContext c v (u + 2)) (rdV v u) hc
      hrd hgd htd (betaU T v u) f g hf hg)
    (fun k hk f g hf hg ↦ congrArg (forgetRest (v "dim") ([] ++ B))
      (mx_pair F (HoareLoop3OuterBound.readContext c v (u + 2)) (rdV v u) hc hrd hgd htd
        (betaU T v u) k (by rw [hNlen] at hk; exact hk) f g hf hg))
  have htr : recW v u (v "W3b") ++ mxW v (u + 2) = recW v (u + 1) 0 := by
    simp [recW, tripsW, slotsW, List.append_assoc]
  rw [htr] at I2
  have hlenT : (recW v (u + 1) 0).length = (tripsW v (u + 1)).length := by
    simp [recW, slotsW]
  have hlen2 : (recW v (u + 1) 0).length = (recW v u (v "W3b")).length + (v "ell" + 1) := by
    rw [hlenT, tripsW_succ_length]
  refine ⟨brInv_congr I2 (fun w hw ↦ tripsW_lt_dim v h (u + 1) (by omega) w
      (by simpa [recW, slotsW] using! hw))
    (fun m hm x _ ↦ ?_) (fun m hm x _ q _ ↦ ?_), ?_⟩
  · unfold tripAmp
    rw [mul_assoc, hlenT, amp_mx T v u m x.2 _ (by rw [← hlen2]; exact hm)
      (fun b hb ↦ labSw_rail F c v hv h aenv ht T hT hold u _ x.1 x.2 hu b hb)]
  · unfold tripLab
    dsimp only
    rw [mx_label F c v hv h aenv ht T hT hold u (m % 2 ^ (recW v u (v "W3b")).length)
      (m / 2 ^ (recW v u (v "W3b")).length) x.1 x.2 hu (Nat.mod_lt _ (Nat.two_pow_pos _)) q,
      Nat.mod_add_div]
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := hB w hw
    have hp := (HoareLoop3RoundCalls.record_partition v (u + 2) (by omega)).1
    rw [show u + 2 + 1 = u + 1 + 2 by omega] at hp
    refine ⟨h1, by omega, fun hm ↦ ?_⟩
    rw [← htr, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h3 hm
    · have := (hNm w).mp hm; omega

end round

#verify_clean round_stage

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
