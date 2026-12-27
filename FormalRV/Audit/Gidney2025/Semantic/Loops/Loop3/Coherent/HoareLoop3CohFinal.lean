import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohOut
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopTail
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentContract

/-!
# Closed coherent gLoop3 row

This module closes the coherent `gLoop3` row. The final Z readout (its parsed framed row) leaves the last
trip's family unchanged (`final_stage`); the given band selects the branch of the stage-order key that holds
the given reading; with the unnamed scratch forgotten, that branch is the parsed `ensures` family with the
`l3Phase` sign. `l3_at` is the row at one binding of its parsed binders, and `l3_row` is the coherent `gLoop3`
source row at the lowered parent, from its callees' parsed rows alone.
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
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareUnloop3Coherent (natOf natOf_testBit natOf_lt outerOf_congr)
open HoareMzFramedRow (lin lout)
open HoareLoop4LawNumeric (bind_values)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-! ### The Z readout of a clean rail, at any readout values -/

theorem lin_eq_lout_gen (V : String → Nat) (G : HoareReadoutContracts.Geometry V) (z q : Nat) :
    lin V 0 z q = lout V 0 z q := by
  by_cases hr : ∃ k < V "W", q = V "base" + V "stride" * k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [HoareMzFramedRow.lin_rail V G 0 z k hk, HoareMzFramedRow.lout_rail V 0 z k hk]
    simp
  by_cases hc : ∃ k < V "W", q = V "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hc
    rw [HoareMzFramedRow.lin_rec V G 0 z k hk, HoareMzFramedRow.lout_rec V G 0 z k hk]
    simp
  push Not at hr hc
  rw [HoareMzFramedRow.lin_off V 0 z q (fun k hk ↦ ⟨hr k hk, hc k hk⟩),
    HoareMzFramedRow.lout_off V 0 z q (fun k hk ↦ ⟨hr k hk, hc k hk⟩)]

/-- The Z readout, read from its parsed row, leaves a pair with a zero rail and zero records
unchanged. -/
theorem mz_pair_gen (F : Nat) (c0 : Ctx) (V : String → Nat) (hvm : HoareMzFramedRow.Values c0 V)
    (G : HoareReadoutContracts.Geometry V) (f g : Nat → Bool)
    (hfr : ∀ k < V "W", f (V "base" + V "stride" * k) = false)
    (hfc : ∀ k < V "W", f (V "cb" + k) = false)
    (hgr : ∀ k < V "W", g (V "base" + V "stride" * k) = false)
    (hgc : ∀ k < V "W", g (V "cb" + k) = false) :
    c_eval (MzOutcomes.mzChain (V "dim") (V "base") (V "stride") (V "cb") (V "W"))
      (outerOf (V "dim") f g) = outerOf (V "dim") f g := by
  have hB := HoareMzFramedRow.block gDefs F c0 V hvm
  unfold Block at hB
  rw [HoareMzFramedRow.row_binders] at hB
  -- the family equation at every amplitude table
  let vIn : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ V "dim")) (Fin 1) ℂ :=
    ∑ z ∈ Finset.range (2 ^ V "dim"), (LinearMap.proj z).smulRight (f_to_vec (V "dim") (lin V 0 z))
  have fam : ∀ a : Nat → ℂ, c_eval (MzOutcomes.mzChain (V "dim") (V "base") (V "stride")
      (V "cb") (V "W")) (vIn a * (vIn a)ᴴ) = vIn a * (vIn a)ᴴ := by
    intro a
    let cc : Ctx := { c0.withVar "x" ((0 : Nat) : ℂ) with amps := ("α", a) ::
      c0.amps }
    have hcc : HoareMzFramedRow.Values cc V :=
      (hvm.bind "x" (by simp [HoareReadoutContracts.names]) _).amp "α" a
    have hx : cc.lookupVar "x" = ((0 : Nat) : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
    have hr := HoareMzFramedRow.requires_of_geometry gDefs F V cc hcc G
    have hBA := hB 0 (by
      rw [valN_toN (valN_pow gDefs F c0 _ _ 2 (V "W") (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (hvm "W" (by simp [HoareReadoutContracts.names]))))]
      exact Nat.two_pow_pos _) a hr
    have hvIn : vIn a = ∑ z ∈ Finset.range (2 ^ V "dim"), a z • f_to_vec (V "dim") (lin V 0 z) := by
      simp [vIn, LinearMap.sum_apply]
    have hamp : ∀ z, cc.lookupAmp "α" z = a z := fun z ↦ by simp [cc, Ctx.lookupAmp]
    have hin : AssertionHolds gDefs F cc (V "dim") HoareMzFramedRow.mzRow.assumes
        (vIn a * (vIn a)ᴴ) := by
      rw [HoareMzFramedRow.row_assumes]
      apply satisfiesKetStab_of_eq
      rw [HoareMzFramedRow.fam_vector gDefs F cc V hcc _ rfl (lin V 0)
        (HoareMzFramedRow.basis_in gDefs F cc V hcc G 0 hx), hvIn]
      simp only [hamp]
    have hE := hBA _ hin
    rw [HoareMzFramedRow.row_ensures] at hE
    change satisfiesKetStab gDefs F cc (V "dim") (HoareMzFramedRow.fam HoareMzFramedRow.outW)
      _ at hE
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (HoareMzFramedRow.names_out gDefs F cc V hcc G),
      HoareMzFramedRow.fam_vector gDefs F cc V hcc _ rfl (lout V 0)
        (HoareMzFramedRow.basis_out gDefs F cc V hcc G 0 hx)] at hE
    change c_eval (MzOutcomes.mzChain (V "dim") (V "base") (V "stride") (V "cb") (V "W")) _ = _
    rw [hE, hvIn]
    have e : ∀ z, f_to_vec (V "dim") (lout V 0 z) = f_to_vec (V "dim") (lin V 0 z) :=
      fun z ↦ f_to_vec_congr _ _ _ (fun q _ ↦ (lin_eq_lout_gen V G z q).symm)
    simp only [hamp, e]
  -- the pair of two members
  have hp := marginal_pair_of_pure_family
    (MzOutcomes.mzChain (V "dim") (V "base") (V "stride") (V "cb") (V "W")) [] vIn vIn
    (fun a ↦ by simp only [forgetRest_nil]; exact fam a)
  have key (z z' : Nat) (hz : z < 2 ^ V "dim") (hz' : z' < 2 ^ V "dim") :
      c_eval (MzOutcomes.mzChain (V "dim") (V "base") (V "stride") (V "cb") (V "W"))
        (outerOf (V "dim") (lin V 0 z) (lin V 0 z')) =
        outerOf (V "dim") (lin V 0 z) (lin V 0 z') := by
    have h1 := hp (Pi.single z 1) (Pi.single z' 1)
    simp (config := { zeta := false }) only [forgetRest_nil] at h1
    have single (x : Nat) (hx : x < 2 ^ V "dim") : vIn (Pi.single x 1) =
        f_to_vec (V "dim") (lin V 0 x) := by
      simp only [vIn, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [Pi.single_apply, hne]
      · intro hn; exact absurd (Finset.mem_range.mpr hx) hn
    unfold outerOf
    rw [← single z hz, ← single z' hz']
    exact h1
  -- the data labels are members
  have mem (u : Nat → Bool) (hur : ∀ k < V "W", u (V "base" + V "stride" * k) = false)
      (huc : ∀ k < V "W", u (V "cb" + k) = false) :
      ∀ q, q < V "dim" → u q = lin V 0 (natOf (V "dim") u) q := by
    intro q hq
    by_cases hr : ∃ k < V "W", q = V "base" + V "stride" * k
    · obtain ⟨k, hk, rfl⟩ := hr
      rw [HoareMzFramedRow.lin_rail V G 0 _ k hk]
      simpa using! hur k hk
    by_cases hc : ∃ k < V "W", q = V "cb" + k
    · obtain ⟨k, hk, rfl⟩ := hc
      rw [HoareMzFramedRow.lin_rec V G 0 _ k hk]
      simpa using! huc k hk
    push Not at hr hc
    rw [HoareMzFramedRow.lin_off V 0 _ q (fun k hk ↦ ⟨hr k hk, hc k hk⟩),
      HoareMzFramedRow.spect_at V _ q hq, natOf_testBit _ _ _ hq]
  rw [outerOf_congr _ _ _ _ (mem f hfr hfc) (mem g hgr hgc),
    key _ _ (natOf_lt _ _) (natOf_lt _ _)]


#verify_clean lin_eq_lout_gen
#verify_clean mz_pair_gen

/-! ### The final Z readout on the last trip's family -/

theorem recW_zero (v : String → Nat) (n : Nat) : recW v n 0 = tripsW v n := by
  simp [recW, slotsW]

section finalgeo
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem mzB_local : mzB v + (v "ell" + 1) = HoareLoop3Layout.localEnd v :=
  (HoareLoop3FinalReadout.geometry v h).2.1

theorem tripsW_ge_cb (n : Nat) (hn : n ≤ v "W3a" - 2) (q : Nat) (hq : q ∈ tripsW v n) :
    v "cb" ≤ q ∧ (q < mzB v ∨ HoareLoop3Layout.localEnd v ≤ q) := by
  have hs := h.local_before_persistent
  rw [mem_tripsW] at hq
  rcases hq with ⟨u', hu', k', hk', rfl⟩ | ⟨u', hu', b, hb, rfl⟩
  · have hsr := (HoareLoop3Layout.step_records v h (u' + 2) k' (by omega) (by omega) hk')
    have hl : v "cb" ≤ HoareLoop3Layout.localEnd v := by
      unfold HoareLoop3Layout.localEnd; omega
    omega
  · have hrg := HoareLoop3RoundCalls.record_geometry v h (u' + 2) (by omega) (by omega)
    have hp := (HoareLoop3RoundCalls.record_partition v (u' + 2) (by omega)).1
    have hmono : HoareLoop3Layout.stepBase v (u' + 2 + 1) 0 ≤ mzB v := by
      unfold mzB HoareLoop3Layout.stepBase
      have := Nat.mul_le_mul_right (HoareLoop3Layout.roundSize v)
        (show u' + 2 + 1 - 2 ≤ v "W3a" - 2 by omega)
      omega
    omega

end finalgeo

#verify_clean recW_zero
#verify_clean mzB_local
#verify_clean tripsW_ge_cb

section final
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The last trip's labels have a clean rail and clean final records. -/
theorem final_adm (M z d : Nat) :
    (∀ k < v "ell" + 1, tripLab T v (v "W3a" - 2) 0 M (z, d) (v "helpBase" + 1 + 3 * k) = false) ∧
      ∀ k < v "ell" + 1, tripLab T v (v "W3a" - 2) 0 M (z, d) (mzB v + k) = false := by
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent
  have hml := mzB_local v h
  have hsp := span_eq v h
  have hcbm : v "cb" ≤ mzB v := (HoareLoop3FinalReadout.geometry v h).2.2
  have hnot (q : Nat) (hq : q < v "cb" ∨ (mzB v ≤ q ∧ q < mzB v + (v "ell" + 1))) :
      q ∉ recW v (v "W3a" - 2) 0 := fun hm ↦ by
    rw [recW_zero] at hm
    have := tripsW_ge_cb v h _ le_rfl q hm
    omega
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · unfold tripLab labAt
    rw [writeBits_notMem _ _ _ _ (hnot _ (Or.inl (by omega))), rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_left ⟨by omega, by omega, by omega⟩,
      HoareLoop3A2InnerInvariant.accumulator_zero, Nat.zero_testBit]
  · unfold tripLab labAt
    have hloc : v "cb" ≤ HoareLoop3Layout.localEnd v := by
      unfold HoareLoop3Layout.localEnd; omega
    rw [writeBits_notMem _ _ _ _ (hnot _ (Or.inr ⟨by omega, by omega⟩)), rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]

/-- The final Z readout, from its parsed framed row, keeps the last trip's family. -/
theorem final_stage (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v (v "W3a" - 2) 0) (tripBands v (v "W3a" - 2)) (S0 v)
      (tripAmp T v (recW v (v "W3a" - 2) 0).length a) (tripLab T v (v "W3a" - 2) 0) rho)
    (hB : BandOK v (v "W3a" - 2) 0 (tripBands v (v "W3a" - 2))) :
    BrInv (recW v (v "W3a" - 2) 0) (tripBands v (v "W3a" - 2)) (S0 v)
      (tripAmp T v (recW v (v "W3a" - 2) 0).length a) (tripLab T v (v "W3a" - 2) 0)
      (c_eval (HoareLoop3FinalReadout.command v) rho) := by
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hml := mzB_local v h
  have hlf := h.local_fit; have hrf := h.records_fit; have ho := h.outer_count
  have hcbm : v "cb" ≤ mzB v := (HoareLoop3FinalReadout.geometry v h).2.2
  have hW : ∀ w ∈ recW v (v "W3a" - 2) 0, w < v "dim" := fun w hw ↦
    tripsW_lt_dim v h _ le_rfl w (by rwa [recW_zero] at hw)
  have hB' : ∀ w ∈ tripBands v (v "W3a" - 2), v "cb" ≤ w ∧ w < mzB v ∧
      w ∉ recW v (v "W3a" - 2) 0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hB w hw
    rw [show v "W3a" - 2 + 2 = v "W3a" by omega] at h2
    exact ⟨h1, h2, h3⟩
  have hBd : ∀ w ∈ tripBands v (v "W3a" - 2), w < v "dim" := fun w hw ↦ by
    have := hB' w hw; omega
  have hnil : ∀ w ∈ ([] : List Nat), w < v "dim" := fun w hw ↦ absurd hw List.not_mem_nil
  have hdnil : ∀ w ∈ ([] : List Nat), ∀ q ∈ recW v (v "W3a" - 2) 0, q ≠ w :=
    fun w hw ↦ absurd hw List.not_mem_nil
  have I1 := stage_plain (recW v (v "W3a" - 2) 0) (tripBands v (v "W3a" - 2)) [] hW hBd hnil
    (fun w hw q hq he ↦ (hB' w hw).2.2 (he ▸ hq)) hdnil (S0 v) _ _ rho I
    (fun f ↦ (∀ k < v "ell" + 1, f (v "helpBase" + 1 + 3 * k) = false) ∧
      ∀ k < v "ell" + 1, f (mzB v + k) = false)
    (fun f f' hag hf ↦ ⟨fun k hk ↦ by
        rw [← hag _ (by omega) (fun hm ↦ by have := hB' _ hm; omega)]; exact hf.1 k hk,
      fun k hk ↦ by
        rw [← hag _ (by omega) (fun hm ↦ by have := hB' _ hm; omega)]; exact hf.2 k hk⟩)
    (fun m _ x _ ↦ final_adm F c v hv h aenv ht T hT hold m x.1 x.2)
    (HoareLoop3FinalReadout.command v) (fun _ ↦ 1) id (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hag w hw hwB ↦ hag w hw hwB) (fun _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [star_one, mul_one, one_smul]
      exact congrArg (forgetRest (v "dim") ([] ++ tripBands v (v "W3a" - 2)))
        (mz_pair_gen 0 (HoareLoop3FinalReadout.readContext c v)
          (HoareLoop3FinalReadout.readValues v)
          (HoareLoop3FinalReadout.read_values c v) (HoareLoop3FinalReadout.read_geometry v h)
          f g hf.1 hf.2 hg.1 hg.2))
  exact brInv_congr I1 hW (fun m _ x _ ↦ mul_one _) (fun m _ x _ q _ ↦ rfl)

/-- The whole lowered `gLoop3` on the parsed input family. -/
theorem parent_inv (a : Idx → ℂ) :
    BrInv (tripsW v (v "W3a" - 2)) (tripBands v (v "W3a" - 2)) (S0 v) (tripAmp T v (nRec v) a)
        (tripLab T v (v "W3a" - 2) 0)
        (c_eval (HoareLoop3A2ParentContract.command v aenv)
          (superOf (v "dim") (S0 v) a (fun p ↦ lab0 v p.1 p.2))) ∧
      BandOK v (v "W3a" - 2) 0 (tripBands v (v "W3a" - 2)) := by
  have I0 := init_chain F c v hv h aenv ht T hT hold a
  obtain ⟨I1, hB1⟩ := start_inv F c v hv h aenv ht T hT hold a _ I0
  obtain ⟨I2, hB2⟩ := trips_stage F c v hv h aenv ht T hT hold a _ I1 hB1 (v "W3a" - 2) le_rfl
  have I3 := final_stage F c v hv h aenv ht T hT hold a _ I2 hB2
  have hlen : (recW v (v "W3a" - 2) 0).length = nRec v := by
    rw [recW_zero, stageW_length v h]
  rw [hlen, recW_zero] at I3
  exact ⟨I3, hB2⟩

end final

#verify_clean final_adm
#verify_clean final_stage
#verify_clean parent_inv

/-! ### Labels against the `ensures` label -/

theorem writeBits_nodup_at (L : List Nat) (hL : L.Nodup) (x : Nat) (f : Nat → Bool) (q : Nat)
    (hq : q ∈ L) : writeBits L x f q = x.testBit (L.idxOf q) := by
  induction L generalizing x f with
  | nil => exact absurd hq List.not_mem_nil
  | cons a L ih =>
    rw [show writeBits (a :: L) x f = writeBits L (x >>> [a].length) (writeBits [a] x f) from
      writeBits_append [a] L x f]
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    by_cases he : q = a
    · subst he
      rw [writeBits_notMem _ _ _ _ ha, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_one_ite, ite_eq_left rfl, List.idxOf_cons_self]
    · have hq' : q ∈ L := (List.mem_cons.mp hq).resolve_left he
      rw [ih hL' _ _ hq', List.idxOf_cons_ne _ (Ne.symm he), List.length_singleton,
        Nat.testBit_shiftRight, Nat.add_comm]

theorem forget_congr {ι : Type} (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (S : Finset ι) (a : ι → ℂ) (F F' : ι → Nat → Bool)
    (hF : ∀ x ∈ S, ∀ w ∈ rs, F x w = false) (hF' : ∀ x ∈ S, ∀ w ∈ rs, F' x w = false)
    (hoff : ∀ x ∈ S, ∀ w < dim, w ∉ rs → F x w = F' x w) :
    forgetRest dim rs (superOf dim S a F) = forgetRest dim rs (superOf dim S a F') := by
  let G : ι → Nat → Bool := fun x w ↦ if w < dim then F x w else false
  let G' : ι → Nat → Bool := fun x w ↦ if w < dim then F' x w else false
  have e1 : superOf dim S a F = superOf dim S a G :=
    HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun _ _ ↦ rfl)
      (fun x _ q hq ↦ by simp [G, hq])
  have e2 : superOf dim S a F' = superOf dim S a G' :=
    HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun _ _ ↦ rfl)
      (fun x _ q hq ↦ by simp [G', hq])
  rw [e1, e2]
  apply HoareQftMeasureRow.forgetRest_superOf_congr dim rs S a G G' hrs
  · intro x hx y hy w hw
    simp only [G, ite_eq_left (hrs w hw), hF x hx w hw, hF y hy w hw]
  · intro x hx y hy w hw
    simp only [G', ite_eq_left (hrs w hw), hF' x hx w hw, hF' y hy w hw]
  · intro x hx w hw
    by_cases hd : w < dim
    · simp only [G, G', ite_eq_left hd]; exact hoff x hx w hd hw
    · simp only [G, G', ite_eq_right hd]

#verify_clean writeBits_nodup_at
#verify_clean forget_congr

section labels
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The last trip's label off the records. -/
theorem tripLab_off (M z d q : Nat) (hq : q ∉ tripsW v (v "W3a" - 2)) :
    tripLab T v (v "W3a" - 2) 0 M (z, d) q =
      writeBits (rail1W v) 0 (labR v (residue T v (v "W3a" - 2) d) z d) q := by
  unfold tripLab labAt
  rw [recW_zero, writeBits_notMem _ _ _ _ hq, HoareLoop3A2InnerInvariant.accumulator_zero]

/-- On every wire the `ensures` leaves unnamed, both labels are clean. -/
theorem labels_unnamed (rec M z d q : Nat) (hq : q < v "dim") (hn : q ∉ outWires v) :
    tripLab T v (v "W3a" - 2) 0 M (z, d) q = false ∧
      outLab v (HoareUnloop3Coherent.oldN T (v "w3") (v "i") d (v "W3a" - 2)) rec z d q = false := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent; have hml := mzB_local v h
  have hsp := span_eq v h
  have hcbm : v "cb" ≤ mzB v := (HoareLoop3FinalReadout.geometry v h).2.2
  have hen : endN v = HoareLoop3Layout.localEnd v := hsp
  simp only [outWires, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, not_or] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, nend⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, nG⟩, nmz⟩ := hn
  have hcb : v "cb" ≤ q := by omega
  have hlt : q < endN v := by omega
  have hW : q ∉ tripsW v (v "W3a" - 2) := fun hm ↦ nG ((stageW_perm v h).mem_iff.mp hm)
  refine ⟨?_, ?_⟩
  · rw [tripLab_off F c v hv h aenv ht T hT hold M z d q hW, rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · unfold outLab
    rw [HoareUnloop3Coherent.clearBand_ite1, ite_eq_right (by omega), writeBits_notMem _ _ _ _ nG]
    simp only [HoareUnloop3Coherent.clearBand_ite1, HoareUnloop3Coherent.clearBand_ite3,
      HoareConstAddCoherent.writeBits_ite1, HoareConstAddCoherent.writeBits_ite3]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]

/-- On every wire the `ensures` names, the last trip's label is the `ensures` label. -/
theorem labels_named (rec z d q : Nat) (hd : d < 2 ^ (v "W3a" * v "w3")) (hq : q < v "dim")
    (hn : q ∈ outWires v) :
    tripLab T v (v "W3a" - 2) 0
        (RecordOrderSelection.reorderReading (tripsW v (v "W3a" - 2)) (givenW v) rec) (z, d) q =
      outLab v (HoareUnloop3Coherent.oldN T (v "w3") (v "i") d (v "W3a" - 2)) rec z d q := by
  obtain ⟨hmod, -⟩ := modulus_eq F c v hv h aenv ht T hT hold
  have e1 := h.dlog_residue; have e2 := h.dlog_windows
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent; have hml := mzB_local v h
  have hsp := span_eq v h
  have hcbm : v "cb" ≤ mzB v := (HoareLoop3FinalReadout.geometry v h).2.2
  have hen : endN v = HoareLoop3Layout.localEnd v := hsp
  have hres : residue T v (v "W3a" - 2) d =
      HoareUnloop3Coherent.oldN T (v "w3") (v "i") d (v "W3a" - 2) := by
    unfold residue HoareUnloop3Coherent.oldN; rw [hmod]
  by_cases hG : q ∈ givenW v
  · have hW : q ∈ tripsW v (v "W3a" - 2) := (stageW_perm v h).mem_iff.mpr hG
    have hreg := tripsW_ge_cb v h _ le_rfl q hW
    unfold tripLab labAt outLab
    rw [recW_zero, writeBits_nodup_at _ (stageW_nodup v h) _ _ _ hW,
      HoareUnloop3Coherent.clearBand_ite1, ite_eq_right (by omega),
      writeBits_nodup_at _ (givenW_nodup v h) _ _ _ hG]
    have hz : (q, (tripsW v (v "W3a" - 2)).idxOf q) ∈ (tripsW v (v "W3a" - 2)).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf hW)
    exact RecordOrderSelection.reorderReading_bit _ _ rec _ hz
  have hW : q ∉ tripsW v (v "W3a" - 2) := fun hm ↦ hG ((stageW_perm v h).mem_iff.mp hm)
  have hslot : ¬ (v "recBase" ≤ q ∧ q < v "recBase" + savedN v) := fun ⟨a1, a2⟩ ↦ hG (by
    have hr := recPos_slot v h (q - v "recBase") (by omega)
    rw [show v "recBase" + (q - v "recBase") = q by omega] at hr
    rw [← hr]
    exact List.mem_map.mpr ⟨q - v "recBase", List.mem_range.mpr (by rw [nRec_eq]; omega), rfl⟩)
  have s3 (a n q' : Nat) (hm : q' ∈ strideWires a 3 n) : a ≤ q' ∧ q' < a + 3 * n := by
    unfold strideWires at hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    omega
  have hreg : q < v "cb" ∨ endN v ≤ q ∨ (mzB v ≤ q ∧ q < mzB v + (v "ell" + 1)) := by
    simp only [outWires, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1] at hn
    rcases hn with ((((((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0
    all_goals first
      | omega
      | (have := s3 _ _ _ h0; omega)
      | exact absurd h0 hG
  rw [tripLab_off F c v hv h aenv ht T hT hold _ z d q hW, hres]
  unfold outLab
  rw [HoareUnloop3Coherent.clearBand_ite1, writeBits_notMem _ _ _ _ hG]
  have hz (k : Nat) : (z / 2 ^ endN v).testBit k = z.testBit (k + endN v) :=
    Nat.testBit_div_two_pow _ _
  simp only [rail1W, labR, lab0_ite, HoareUnloop3Coherent.clearBand_ite1,
    HoareUnloop3Coherent.clearBand_ite3, HoareConstAddCoherent.writeBits_ite1,
    HoareConstAddCoherent.writeBits_ite3, hz, Nat.zero_testBit]
  rcases hreg with hr | hr | hr
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1; omega
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]

end labels

#verify_clean tripLab_off
#verify_clean labels_unnamed
#verify_clean labels_named

/-! ### The given band, the requires, the amplitude -/

theorem recPos_ge_cb (v : String → Nat) (h : HoareLoop3Layout.Layout v) (t : Nat)
    (ht : t < nRec v) : v "cb" ≤ recPosV v t := by
  have hs := h.local_before_persistent
  have hl : v "cb" ≤ HoareLoop3Layout.localEnd v := by
    unfold HoareLoop3Layout.localEnd; omega
  rcases recPos_region v h t ht with ⟨_, e⟩ | ⟨a1, _⟩
  · omega
  · obtain ⟨n, b, hn, hb, rfl⟩ := split_mx v h t a1 ht
    rw [recPos_mx v h _ _ hn hb]
    have := (HoareLoop3RoundCalls.record_geometry v h (n + 2) (by omega) (by omega)).1
    omega

/-- The given band's wires are the records at `l3RecPos`. -/
theorem given_wires (G : Nat) (cc : Ctx) (v : String → Nat) (hw : ∀ s, cc.lookupVar s = (v s : ℂ))
    (h : HoareLoop3Layout.Layout v) (htop : v "top" ≤ v "cb") (hrb : cc.recBase = v "top") :
    (Band.mapped .c "t" NE (recPosE.sub (.var "top"))).wires l3Defs (G + 1) cc = givenW v := by
  have ha := h.outer_count
  have hn : SExpr.evalF l3Defs (G + 1) cc NE = ((nRec v : Nat) : ℂ) := by
    have vv (s : String) := valN_var l3Defs (G + 1) cc s (v s) (hw s)
    have := evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (evalF_lit_any _ _ _ 2) ha)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "W3b") (vv "ell")) (evalF_lit_any _ _ _ 1))
    unfold NE; rw [this]; unfold nRec tripLen; congr 2
  unfold givenW
  simp only [Band.wires]
  rw [valN_toN hn]
  have hsp : ((Space.c == Space.c) = true) := by decide
  simp only [hsp, ite_true, hrb]
  apply List.map_congr_left
  intro t htm
  have ht' := List.mem_range.mp htm
  have hwt := bind_values cc v hw "t" t
  have vt (s : String) (hs : s ≠ "t") (fl : Nat) :
      SExpr.evalF l3Defs fl (cc.withVar "t" (t : ℂ)) (.var s) = (v s : ℂ) := by
    apply valN_var
    simpa [Symbolic.Env.update, hs] using! hwt s
  have hp := HoareUnloop3Coherent.l3RecPos_app_value G (cc.withVar "t" (t : ℂ)) (.var "t")
    (.var "w3") (.var "W3a") (.var "W3b") (.var "ell") (.var "recBase") (.var "cb") t (v "w3")
    (v "W3a") (v "W3b") (v "ell") (v "recBase") (v "cb")
    (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
    (vt "w3" (by decide) _) (vt "W3a" (by decide) _) (vt "W3b" (by decide) _)
    (vt "ell" (by decide) _) (vt "recBase" (by decide) _) (vt "cb" (by decide) _) ha
  have hp' : SExpr.evalF l3Defs (G + 1) (cc.withVar "t" (t : ℂ)) recPosE =
      ((recPosV v t : Nat) : ℂ) := by
    unfold recPosE; rw [defs_eq, hp]; rfl
  have hge := recPos_ge_cb v h t ht'
  rw [valN_toN (valN_sub _ _ _ _ _ _ _ hp' (vt "top" (by decide) _) (by omega))]
  omega

theorem hold_draft (F : Nat) (c : Ctx) (hr : SProp'.holds l3Defs F c draft.requires) :
    SProp'.holds gDefs F c HoareLoop3RecordGuard.loopRow.requires := by
  have hr' := (holds_l3 F draft.requires (by
    intro n hn
    simp [draft, SProp'.appsOf, SExpr.appsOf, gNames] at hn ⊢
    tauto) c).mp hr
  rw [← draft_eq]; exact hr'

theorem sqrt_half_pow (n : Nat) :
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ n = 1 / ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
  have h1 : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  have h2 : Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [h1, h2]
  push_cast
  rw [inv_pow, one_div]

/-- The row's fuel. -/
def rowFuel (F : Nat) (v : String → Nat) : Nat :=
  HoareLoop3TableAgreement.fuel (F + 2 * v "W3a" + 2 * v "W3b" + 40) v

#verify_clean recPos_ge_cb
#verify_clean given_wires
#verify_clean hold_draft
#verify_clean sqrt_half_pow

/-! ### The conditional row -/

section row
variable (G : Nat) (cc : Ctx) (w : String → Nat) (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
  (hpg : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3")) (ha : 2 ≤ w "W3a")
  (T : Tables) (hT : T.At cc) (hp1 : 1 < T.pr (w "i"))
  (hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3"))
  (hGb : 2 * w "W3a" + 2 * w "W3b" + 20 ≤ G)
include hw hpg ha hT hp1 hcap hGb

/-- The `ensures` label at a member. -/
theorem basis_at (p : Idx) :
    basisOf l3Defs (G + 1) (ctx2 cc p) outW (fun _ ↦ false) =
      outLab w (HoareUnloop3Coherent.oldN T (w "w3") (w "i") p.2 (w "W3a" - 2)) (w "rec") p.1
        p.2 := by
  have hwp : ∀ s, (ctx2 cc p).lookupVar s = (HoareUnloop3Coherent.valsR w p s : ℂ) :=
    HoareUnloop3Coherent.ctxR_values cc w hw p
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") :
      HoareUnloop3Coherent.valsR w p s = w s := HoareUnloop3Coherent.valsR_ne w p s h1 h2
  rw [out_basis G (ctx2 cc p) (HoareUnloop3Coherent.valsR w p) hwp
    (by rw [e "w3" (by decide) (by decide)]; exact hpg)
    (by rw [e "W3a" (by decide) (by decide)]; exact ha) T
    (by rw [e "i" (by decide) (by decide), e "W3b" (by decide) (by decide),
      e "w3" (by decide) (by decide)]; exact hcap)
    (by rw [e "W3a" (by decide) (by decide), e "W3b" (by decide) (by decide)]; omega) hT
    (by rw [e "i" (by decide) (by decide)]; exact hp1),
    outLab_vals, e "w3" (by decide) (by decide), e "i" (by decide) (by decide),
    e "W3a" (by decide) (by decide), e "rec" (by decide) (by decide)]
  simp [HoareUnloop3Coherent.valsR, Symbolic.Env.update]

/-- The wires the `ensures` names. -/
theorem named_iff (q : Nat) :
    q ∈ Ket.wires l3Defs (G + 1) cc (HoareUnloop3Coherent.rdFam coefE outW) ↔ q ∈ outWires w :=
  fam2_mem l3Defs (G + 1) cc w hw coefE outW q (q ∈ outWires w) (fun p _ ↦ by
    have hwp : ∀ s, (ctx2 cc p).lookupVar s = (HoareUnloop3Coherent.valsR w p s : ℂ) :=
      HoareUnloop3Coherent.ctxR_values cc w hw p
    have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") :
        HoareUnloop3Coherent.valsR w p s = w s := HoareUnloop3Coherent.valsR_ne w p s h1 h2
    rw [out_wires G (ctx2 cc p) (HoareUnloop3Coherent.valsR w p) hwp
      (by rw [e "w3" (by decide) (by decide)]; exact hpg)
      (by rw [e "W3a" (by decide) (by decide)]; exact ha) T
      (by rw [e "i" (by decide) (by decide), e "W3b" (by decide) (by decide),
        e "w3" (by decide) (by decide)]; exact hcap)
      (by rw [e "W3a" (by decide) (by decide), e "W3b" (by decide) (by decide)]; omega),
      outWires_vals])

end row

#verify_clean basis_at
#verify_clean named_iff

/-- The coherent `gLoop3` row at one binding of its parsed binders. -/
theorem l3_at (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv)
    (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At cc)
    (hrb : cc.recBase = w "top")
    (hr : SProp'.holds l3Defs (rowFuel F w) cc draft.requires) :
    RecordRows.At draft.given draft l3Defs (rowFuel F w) cc (w "dim")
      (HoareLoop3A2ParentContract.command w aenv) := by
  have hold : SProp'.holds gDefs
      (HoareLoop3TableAgreement.fuel (F + 2 * w "W3a" + 2 * w "W3b" + 40) w) cc
      HoareLoop3RecordGuard.loopRow.requires := hold_draft _ cc hr
  obtain ⟨h, htop⟩ := layout_draft _ cc w hw hr
  obtain ⟨hmod, hmle⟩ := modulus_eq (F + 2 * w "W3a" + 2 * w "W3b" + 40) cc w hw h aenv ht T hT hold
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") := by
    rw [← hmod]; exact hmle.trans (Nat.pow_le_pow_right (by norm_num) h.covers_residue)
  have hp1 : 1 < T.pr (w "i") := by have := h.modulus_pos; omega
  have hpg : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  have ha := h.outer_count
  obtain ⟨G, hG⟩ : ∃ G, rowFuel F w = G + 1 :=
    ⟨rowFuel F w - 1, by unfold rowFuel HoareLoop3TableAgreement.fuel; omega⟩
  have hGb : 2 * w "W3a" + 2 * w "W3b" + 20 ≤ G := by
    unfold rowFuel HoareLoop3TableAgreement.fuel at hG; omega
  have hs := h.local_before_persistent; have hml := mzB_local w h
  have hlf := h.local_fit; have hrf := h.records_fit
  have hsp := span_eq w h
  have hen : endN w = HoareLoop3Layout.localEnd w := hsp
  have hcbm : w "cb" ≤ mzB w := (HoareLoop3FinalReadout.geometry w h).2.2
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have e1 := h.dlog_residue; have e2 := h.dlog_windows
  have hpw := Nat.two_pow_pos (2 * w "w3")
  rw [given_shape]
  unfold RecordRows.At
  refine ⟨⟨_, assumes_shape, rfl⟩, ?_⟩
  intro ρ hρ
  rw [assumes_shape] at hρ
  obtain ⟨hρ1, -⟩ := hρ
  change satisfiesKetStab l3Defs (rowFuel F w) cc (w "dim") (HoareUnloop3Coherent.rdFam (.amp "α" idxE) inW) ρ at hρ1
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (in_rest _ cc w hw hpg ha),
    in_vector _ cc w hw hpg ha, ← superOf_eq_ket] at hρ1
  subst hρ1
  obtain ⟨I, hB⟩ := parent_inv (F + 2 * w "W3a" + 2 * w "W3b" + 40) cc w hw h aenv ht T hT hold
    (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
  rw [ensures_shape, hG]
  refine ⟨⟨_, rfl, rfl⟩, ?_, ?_⟩
  · show ClassicalOnWires (w "dim")
      ((Band.mapped .c "t" NE (recPosE.sub (.var "top"))).wires l3Defs (G + 1) cc) _
    rw [given_wires G cc w hw h htop hrb]
    exact RecordOrderSelection.classical_perm _ _ _ (stageW_perm w h) (givenW_nodup w h) _ I.cl
  · have hsel : selectedRecord l3Defs (G + 1) cc (w "dim")
        (Band.mapped .c "t" NE (recPosE.sub (.var "top")), SExpr.var "rec")
        (c_eval (HoareLoop3A2ParentContract.command w aenv)
          (superOf (w "dim") (S0 w) (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
            (fun p ↦ lab0 w p.1 p.2))) =
        keyBranch (w "dim") (tripsW w (w "W3a" - 2))
          (RecordOrderSelection.reorderReading (tripsW w (w "W3a" - 2)) (givenW w) (w "rec"))
          (c_eval (HoareLoop3A2ParentContract.command w aenv)
            (superOf (w "dim") (S0 w) (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
              (fun p ↦ lab0 w p.1 p.2))) := by
      unfold selectedRecord
      simp only
      rw [given_wires G cc w hw h htop hrb, evalF_var_any, hw, toN_natCast]
      have hb := RecordOrderSelection.branch_reorder (w "dim") (tripsW w (w "W3a" - 2))
        (givenW w) (w "rec") (stageW_perm w h) (givenW_nodup w h)
        (c_eval (HoareLoop3A2ParentContract.command w aenv)
          (superOf (w "dim") (S0 w) (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
            (fun p ↦ lab0 w p.1 p.2)))
      unfold RecordPackedSequence.branch at hb
      rw [← hb]
      rfl
    rw [hsel]
    refine ⟨?_, fun p hp ↦ absurd hp List.not_mem_nil⟩
    change satisfiesKetStab l3Defs (G + 1) cc (w "dim") (HoareUnloop3Coherent.rdFam coefE outW) _
    unfold satisfiesKetStab
    simp only
    rw [fam2_vector _ _ cc w hw coefE outW outW_basis, ← superOf_eq_ket]
    have hRm : ∀ q, q ∈ restWires (w "dim") (Ket.wires l3Defs (G + 1) cc (HoareUnloop3Coherent.rdFam coefE outW)) ↔
        q < w "dim" ∧ q ∉ outWires w := by
      intro q
      unfold restWires
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      rw [named_iff G cc w hw hpg ha T hT hp1 hcap hGb q]
    have s3 (a n q' : Nat) (hm : q' ∈ strideWires a 3 n) : a ≤ q' ∧ q' < a + 3 * n := by
      unfold strideWires at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have := List.mem_range.mp hi
      omega
    have hsub : ∀ q ∈ tripBands w (w "W3a" - 2),
        q ∈ restWires (w "dim") (Ket.wires l3Defs (G + 1) cc (HoareUnloop3Coherent.rdFam coefE outW)) := by
      intro q hq
      obtain ⟨h1, h2, h3⟩ := hB q hq
      rw [show w "W3a" - 2 + 2 = w "W3a" by omega] at h2
      change q < mzB w at h2
      rw [recW_zero] at h3
      have hG' : q ∉ givenW w := fun hm ↦ h3 ((stageW_perm w h).mem_iff.mpr hm)
      rw [hRm]
      refine ⟨by omega, fun hn ↦ ?_⟩
      simp only [outWires, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1] at hn
      rcases hn with ((((((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0
      all_goals first
        | omega
        | (have := s3 _ _ _ h0; omega)
        | exact hG' h0
    have hfit : ∀ q ∈ tripBands w (w "W3a" - 2), q < w "dim" :=
      fun q hq ↦ ((hRm q).mp (hsub q hq)).1
    rw [← forgetRest_absorb_subset _ _ _ hsub hfit,
      I.br _ (RecordOrderSelection.reorderReading_lt _ _ _),
      forgetRest_absorb_subset _ _ _ hsub hfit]
    have hamp : ∀ p ∈ S0 w, tripAmp T w (nRec w)
        (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
        (RecordOrderSelection.reorderReading (tripsW w (w "W3a" - 2)) (givenW w) (w "rec")) p =
        SExpr.evalF l3Defs (G + 1) (ctx2 cc p) coefE := by
      intro p _
      unfold tripAmp ampAt
      rw [coef_value G cc w hw ha T hT hp1 hcap hGb p, phase_eq w h T hmod (w "rec") p.2, sqrt_half_pow]
      ring
    rw [HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ hamp (fun _ _ _ _ ↦ rfl)]
    apply forget_congr (w "dim") _ (fun q hq ↦ ((hRm q).mp hq).1) (S0 w)
    · intro x _ q hq
      obtain ⟨hq1, hq2⟩ := (hRm q).mp hq
      exact (labels_unnamed _ cc w hw h aenv ht T hT hold (w "rec") _ x.1 x.2 q hq1 hq2).1
    · intro x _ q hq
      obtain ⟨hq1, hq2⟩ := (hRm q).mp hq
      rw [basis_at G cc w hw hpg ha T hT hp1 hcap hGb x]
      exact (labels_unnamed _ cc w hw h aenv ht T hT hold (w "rec") 0 x.1 x.2 q hq1 hq2).2
    · intro x hx q hq hqR
      have hn : q ∈ outWires w := by
        by_contra hc; exact hqR ((hRm q).mpr ⟨hq, hc⟩)
      rw [basis_at G cc w hw hpg ha T hT hp1 hcap hGb x]
      have hd : x.2 < 2 ^ (w "W3a" * w "w3") :=
        Finset.mem_range.mp (Finset.mem_product.mp hx).2
      exact labels_named _ cc w hw h aenv ht T hT hold (w "rec") x.1 x.2 q hd hq hn

/-- The coherent `gLoop3` source row at the lowered parent, from its callees' parsed
rows alone. -/
theorem l3_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (hrb : c.recBase = v "top") :
    SourceRow draft l3Defs (rowFuel F v) c (v "dim")
      (HoareLoop3A2ParentContract.command v aenv) := by
  unfold SourceRow RecordRows.Row
  rw [binders_shape]
  intro i _ rec _ g hr
  exact l3_at F _ (Symbolic.Env.update (Symbolic.Env.update v "i" i) "rec" rec) aenv
    (fun s ↦ bind_values _ _ (bind_values c v hv "i" i) "rec" rec s) ht T hT hrb hr

#verify_clean l3_at
#verify_clean l3_row

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
