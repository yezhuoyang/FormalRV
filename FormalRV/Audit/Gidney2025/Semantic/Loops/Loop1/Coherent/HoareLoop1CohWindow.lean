import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohStages

/-!
# One `gLoop1` window on a retained family

This module proves `window_step`: one window of `gLoop1` carries a retained family of window-`j` labels
to the retained family of window-`(j+1)` labels. The window's eight statements are chained as
branch-invariant stages: the copy, the power product, the table and the placed adder (`stage_frames`);
the X-readout, which writes the readout records and branches on them (`HoareLoop3Coherent.stage_branch`,
from `mxDescending`'s parsed row); the vent, a stage keyed on those records (`stage_keyed`); the release
and the uncopy. On every branch the vent cancels the readout's sign (`phase_cancel`), so the branches
differ only on their records, at weight `√(1/2)^D`, and merge into the retained family of the next window
(`merge_records`); `window_perm` orders the forgotten records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_succ bandOverW_off)
open GEWordContract (forgetRest_perm)
open HoareLoop3Coherent (BrInv keyL keyBranch MxAdm mxPhi)
open HoareLoop1Lowering (copyCommand ppCommand tableCommand adderCommand mxCommand ventCommand
  releaseCommand iterationCommand mxBase relBase)
open HoareLoop1LookupContract (recordStride)
open HoareAddNoCarryChain (recsD mem_recsD)
open HoareAddNoCarryLabels (addAct)

/-! ### Record lists -/

theorem recsD_perm_recs (cb k : Nat) : (recsD cb k).Perm (HoareAddNoCarryCoherent.recs cb k) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (HoareAddNoCarryRow.recsD_nodup cb k)
    ((List.nodup_range).map (fun a b h ↦ Nat.add_left_cancel h))
  ext w
  simp only [List.mem_toFinset, mem_recsD, List.mem_map, List.mem_range]
  constructor
  · intro h; exact ⟨w - cb, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

theorem stride1_eq_recs (a n : Nat) : strideWires a 1 n = HoareAddNoCarryCoherent.recs a n := by
  unfold strideWires HoareAddNoCarryCoherent.recs
  simp only [Nat.one_mul]

/-- the records a window forgets, in the order its stages forget them, are the next
window's record prefix -/
theorem window_perm (v : String → Nat) (G : Geo v) (j : Nat) :
    (strideWires (mxBase v j) 1 (v "D") ++ (HoareAddNoCarryCoherent.recs (relBase v j) (lk v) ++
      (recsD (v "cb" + j * recordStride v) (v "D" - 2 + 1) ++ allRecs v j))).Perm
        (allRecs v (j + 1)) := by
  have hD : v "D" - 2 + 1 = v "D" - 1 := by have := G.D2; omega
  rw [stride1_eq_recs, hD]
  refine (List.Perm.append_left _ (List.Perm.append_left _
    (List.Perm.append_right (allRecs v j) (recsD_perm_recs _ _)))).trans ?_
  change List.Perm _ (allRecs v j ++ winRecs v j)
  unfold winRecs
  rw [recordBase_eq]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_append]
  omega

/-! ### The readout's labels -/

theorem bandOverW_pt (bg bg' : Nat → Bool) (wire : Nat → Nat) (x w : Nat) (h : bg w = bg' w) :
    ∀ n, bandOverW bg wire n x w = bandOverW bg' wire n x w
  | 0 => h
  | n + 1 => by
    rw [bandOverW_succ, bandOverW_succ]
    by_cases hw : w = wire n
    · subst hw; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ hw, update_neq _ _ _ _ hw]
      exact bandOverW_pt bg bg' wire x w h n

theorem branch_pt (base stride cb n m : Nat) (f f' : Nat → Bool) (w : Nat) (h : f w = f' w) :
    HoareXReadoutInstrument.branch base stride cb n m f w =
      HoareXReadoutInstrument.branch base stride cb n m f' w := by
  unfold HoareXReadoutInstrument.branch
  exact bandOverW_pt _ _ _ _ _ (bandOverW_pt _ _ _ _ _ h n) n

/-- the readout's admission reads only the rail, the records and the address -/
theorem mxAdm_congr (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")
    (tanf : Nat → Nat) (B : List Nat) (hB : ∀ w ∈ B, v "cb" ≤ w ∧ w < mxBase v j)
    (f f' : Nat → Bool) (hag : ∀ w, w < v "dim" → w ∉ B → f w = f' w)
    (hf : MxAdm (Loop1ReadoutGraph.values v j) (Loop1ReadoutGraph.beta v tanf j) f) :
    MxAdm (Loop1ReadoutGraph.values v j) (Loop1ReadoutGraph.beta v tanf j) f' := by
  have := G.dlog_addr; have := G.addr_pp; have := G.D2; have hst := G.stride
  have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
  have hcd : v "cb" + v "W1" * recordStride v ≤ v "dim" := G.cb_dim
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hmx := mxBase_eq v j
  have hnot (w : Nat) (hw : w < v "cb" ∨ mxBase v j ≤ w) : w ∉ B := fun hm' ↦ by
    have := hB w hm'; omega
  have hbeta : Loop1ReadoutGraph.beta v tanf j (ReadoutGraphCaller.canonical
      (Loop1ReadoutGraph.values v j) f) = Loop1ReadoutGraph.beta v tanf j
        (ReadoutGraphCaller.canonical (Loop1ReadoutGraph.values v j) f') := by
    unfold Loop1ReadoutGraph.beta
    congr 1
    unfold Loop1ReadoutGraph.address
    apply bitWord_congr
    intro i hi
    unfold ReadoutGraphCaller.canonical
    change (bitWord (HoareXReadoutInstrument.branch (v "dlogBase") 3 (mxBase v j) (v "D") 0 f)
        (v "dim")).testBit (v "addrBase" + i) = (bitWord (HoareXReadoutInstrument.branch
          (v "dlogBase") 3 (mxBase v j) (v "D") 0 f') (v "dim")).testBit (v "addrBase" + i)
    rw [testBit_bitWord _ _ _ (show v "addrBase" + i < v "dim" by omega),
      testBit_bitWord _ _ _ (show v "addrBase" + i < v "dim" by omega)]
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
        (fun k hk ↦ by omega),
      HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
        (fun k hk ↦ by omega)]
    exact hag _ (by omega) (hnot _ (Or.inl (by omega)))
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · change k < v "D" at hk
    change f' (mxBase v j + k) = false
    rw [← hag (mxBase v j + k) (by omega) (hnot _ (Or.inr (by omega)))]
    exact hf.1 k hk
  · change k < v "D" at hk
    change f' (v "dlogBase" + 3 * k) = _
    rw [← hag (v "dlogBase" + 3 * k) (by omega) (hnot _ (Or.inl (by omega))), ← hbeta]
    exact hf.2 k hk

#verify_clean window_perm
#verify_clean mxAdm_congr

/-! ### One window -/

/-- A retained family of window-`j` labels passes through window `j` to the retained family
of window-`(j+1)` labels, the window's records forgotten with the older ones. -/
theorem window_step (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (G : Geo v) (aenv : ArrEnv) (j : Nat) (hj : j < v "W1") {ι : Type} (S : Finset ι)
    (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 y : ι → Nat)
    (hsp : ∀ x ∈ S, ∀ q, v "dim" ≤ q → sp x q = false)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (v "dim") (allRecs v j) rho = forgetRest (v "dim") (allRecs v j)
      (superOf (v "dim") S a (fun x ↦ lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j))) :
    (c_eval (iterationCommand v j aenv) rho).PosSemidef ∧
      forgetRest (v "dim") (allRecs v (j + 1)) (c_eval (iterationCommand v j aenv) rho) =
        forgetRest (v "dim") (allRecs v (j + 1)) (superOf (v "dim") S a
          (fun x ↦ lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (j + 1))) := by
  -- the geometry
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.D2
  have hpp := G.pp_cb
  have hst := G.stride
  have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
  have hcd : v "cb" + v "W1" * recordStride v ≤ v "dim" := G.cb_dim
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hwl := width_le v j
  set tanf := arrAt aenv "Tanf" with htanf
  set rb := v "cb" + j * recordStride v with hrb
  have hmx : mxBase v j = rb + (v "D" - 1) := mxBase_eq v j
  have hrl : relBase v j = rb + (2 * v "D" - 1) := relBase_eq v j
  -- the record lists
  set B0 := allRecs v j with hB0def
  set Radd := recsD rb (v "D" - 2 + 1) with hRadd
  set N := strideWires (mxBase v j) 1 (v "D") with hN
  set Rrel := HoareAddNoCarryCoherent.recs (relBase v j) (lk v) with hRrel
  have memB0 (w : Nat) : w ∈ B0 ↔ v "cb" ≤ w ∧ w < rb := mem_allRecs v G j w
  have memRadd (w : Nat) : w ∈ Radd ↔ rb ≤ w ∧ w < rb + (v "D" - 2 + 1) := mem_recsD _ _ w
  have memN (w : Nat) : w ∈ N ↔ mxBase v j ≤ w ∧ w < mxBase v j + v "D" :=
    FormalRV.QParamSpec.BasisRail.mem_stride1 _ _ w
  have memRrel (w : Nat) : w ∈ Rrel ↔ relBase v j ≤ w ∧ w < relBase v j + lk v := by
    rw [HoareAddNoCarryCoherent.mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨w - relBase v j, by omega, by omega⟩
  have memB1 (w : Nat) (hw : w ∈ Radd ++ B0) : v "cb" ≤ w ∧ w < mxBase v j := by
    rcases List.mem_append.mp hw with h | h
    · have := (memRadd w).mp h; omega
    · have := (memB0 w).mp h; omega
  have hB0d : ∀ w ∈ B0, w < v "dim" := fun w hw ↦ by have := (memB0 w).mp hw; omega
  have hB0c : ∀ w ∈ B0, v "cb" ≤ w := fun w hw ↦ ((memB0 w).mp hw).1
  have hRaddd : ∀ w ∈ Radd, w < v "dim" := fun w hw ↦ by have := (memRadd w).mp hw; omega
  have hB1d : ∀ w ∈ Radd ++ B0, w < v "dim" := fun w hw ↦ by have := memB1 w hw; omega
  have hB1c : ∀ w ∈ Radd ++ B0, v "cb" ≤ w := fun w hw ↦ (memB1 w hw).1
  have hNd : ∀ w ∈ N, w < v "dim" := fun w hw ↦ by have := (memN w).mp hw; omega
  have hNc : ∀ w ∈ N, v "cb" ≤ w := fun w hw ↦ by have := (memN w).mp hw; omega
  have hRreld : ∀ w ∈ Rrel, w < v "dim" := fun w hw ↦ by have := (memRrel w).mp hw; omega
  have hNB1 : ∀ w ∈ Radd ++ B0, ∀ q ∈ N, q ≠ w := fun w hw q hq ↦ by
    have := memB1 w hw; have := (memN q).mp hq; omega
  have hNRrel : ∀ w ∈ Rrel, ∀ q ∈ N, q ≠ w := fun w hw q hq ↦ by
    have := (memRrel w).mp hw; have := (memN q).mp hq; omega
  have hRB1d : ∀ w ∈ Rrel ++ (Radd ++ B0), w < v "dim" := fun w hw ↦ by
    rcases List.mem_append.mp hw with h | h
    · exact hRreld w h
    · exact hB1d w h
  have hRB1c : ∀ w ∈ Rrel ++ (Radd ++ B0), v "cb" ≤ w := fun w hw ↦ by
    rcases List.mem_append.mp hw with h | h
    · have := (memRrel w).mp h; omega
    · exact hB1c w h
  have hNRB1 : ∀ w ∈ Rrel ++ (Radd ++ B0), ∀ q ∈ N, q ≠ w := fun w hw q hq ↦ by
    rcases List.mem_append.mp hw with h | h
    · exact hNRrel w h q hq
    · exact hNB1 w h q hq
  -- the labels stay `false` above the register
  have hhigh (π₀ : (Nat → Bool) → Nat → Bool) (hπ : FramesIn (fun s ↦ v "cb" ≤ s) π₀)
      (f : Nat → Bool) (hf : ∀ q, v "dim" ≤ q → f q = false) :
      ∀ q, v "dim" ≤ q → π₀ f q = false := fun q hq ↦ by
    rw [hπ.fixes f q (by omega)]; exact hf q hq
  have h0 : ∀ x ∈ S, ∀ q, v "dim" ≤ q → lab v tanf (sp x) (x0 x) (y x) j q = false := by
    intro x hx q hq
    rw [lab_out v tanf (sp x) (x0 x) (y x) j q
      ⟨by omega, by omega, by omega, by omega, by omega⟩]
    exact hsp x hx q hq
  have h1 : ∀ x ∈ S, ∀ q, v "dim" ≤ q → g1 v tanf (sp x) (x0 x) (y x) j q = false :=
    fun x hx ↦ hhigh _ (copy_frames v G j hj) _ (h0 x hx)
  have h2 : ∀ x ∈ S, ∀ q, v "dim" ≤ q → g2 v tanf (sp x) (x0 x) (y x) j q = false :=
    fun x hx ↦ hhigh _ (pp_frames v G) _ (h1 x hx)
  have h3 : ∀ x ∈ S, ∀ q, v "dim" ≤ q → g3 v tanf (sp x) (x0 x) (y x) j q = false :=
    fun x hx ↦ hhigh _ (table_frames v G j aenv) _ (h2 x hx)
  have h4 : ∀ x ∈ S, ∀ q, v "dim" ≤ q → g4 v tanf (sp x) (x0 x) (y x) j q = false :=
    fun x hx ↦ hhigh _ (adder_frames v G) _ (h3 x hx)
  have h5 (M : Nat) (x : ι) (hx : x ∈ S) : ∀ q, v "dim" ≤ q →
      g5 v tanf (sp x) (x0 x) (y x) j M q = false := fun q hq ↦ by
    unfold g5
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
      (fun k hk ↦ by omega)]
    exact h4 x hx q hq
  have h6 (M : Nat) (x : ι) (hx : x ∈ S) :
      ∀ q, v "dim" ≤ q → g6 v tanf (sp x) (x0 x) (y x) j M q = false :=
    hhigh _ (release_frames v G) _ (h5 M x hx)
  -- stage 1: the copy
  have I0 := brInv_start B0 S a (fun x ↦ lab v tanf (sp x) (x0 x) (y x) j) rho hpos he
  have I1 := stage_frames (cb := v "cb") [] B0 [] (by simp) hB0d (by simp) (by simp) (by simp)
    (by simp) hB0c S _ _ rho I0 (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (copyCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) (copyAct v j)
    (copy_frames v G j hj) (copy_rows v G j hj F c B0)
  rw [List.nil_append] at I1
  have I1' : BrInv [] B0 S (fun _ ↦ a) (fun _ x ↦ g1 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (copyCommand v j) rho) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h0 x hx)]; rfl)
  -- stage 2: the power product
  have I2 := stage_frames (cb := v "cb") [] B0 [] (by simp) hB0d (by simp) (by simp) (by simp)
    (by simp) hB0c S _ _ _ I1' (PpClean v)
    (fun f f' hag hf s hs ↦ by
      rw [← hag (v "ppBase" + s) (by omega) (fun h ↦ by have := (memB0 _).mp h; omega)]
      exact hf s hs)
    (fun _ _ x _ s hs ↦ g1_pp v tanf (sp x) (x0 x) (y x) j G s hs) (ppCommand v) (fun _ ↦ 1)
    (fun _ _ _ _ _ ↦ rfl) _ (pp_frames v G) (pp_rows v G j F c hv B0)
  rw [List.nil_append] at I2
  have I2' : BrInv [] B0 S (fun _ ↦ a) (fun _ x ↦ g2 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (ppCommand v) (c_eval (copyCommand v j) rho)) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h1 x hx)]; rfl)
  -- stage 3: the table
  have I3 := stage_frames (cb := v "cb") [] B0 [] (by simp) hB0d (by simp) (by simp) (by simp)
    (by simp) hB0c S _ _ _ I2' (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (tableCommand v j aenv) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (tblAct v j aenv) (table_frames v G j aenv) (table_rows v G j aenv B0)
  rw [List.nil_append] at I3
  have I3' : BrInv [] B0 S (fun _ ↦ a) (fun _ x ↦ g3 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (tableCommand v j aenv) (c_eval (ppCommand v) (c_eval (copyCommand v j) rho))) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I3 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h2 x hx)]; rfl)
  -- stage 4: the placed adder
  have I4 := stage_frames (cb := v "cb") [] B0 Radd (by simp) hB0d hRaddd (by simp) (by simp)
    (by simp) hB0c S _ _ _ I3' (AdderAdm (v "D" - 2) rb (v "dlogBase"))
    (fun f f' hag hf ↦ ⟨fun k hk ↦ by
        rw [← hag (v "dlogBase" + 3 * k + 2) (by omega)
          (fun h ↦ by have := (memB0 _).mp h; omega)]
        exact hf.1 k hk,
      fun k hk ↦ by
        rw [← hag (rb + k) (by omega) (fun h ↦ by have := (memB0 _).mp h; omega)]
        exact hf.2 k hk⟩)
    (fun _ _ x _ ↦ ⟨g3_clean v tanf (sp x) (x0 x) (y x) j G, fun k hk ↦ by
      rw [g3_off v tanf (sp x) (x0 x) (y x) j G (rb + k) (fun k' hk' ↦ by omega),
        g2_high v tanf (sp x) (x0 x) (y x) j G (rb + k) (by omega),
        g1_off v tanf (sp x) (x0 x) (y x) j (rb + k) (fun i hi ↦ by omega),
        lab_rec v tanf (sp x) (x0 x) (y x) j G (rb + k) ⟨by omega, by omega⟩]⟩)
    (adderCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) _ (adder_frames v G)
    (adder_rows v G j hj F c B0)
  have I4' : BrInv [] (Radd ++ B0) S (fun _ ↦ a) (fun _ x ↦ g4 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv) (c_eval (ppCommand v)
        (c_eval (copyCommand v j) rho)))) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I4 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h3 x hx)]; rfl)
  -- stage 5: the X-readout, from `mxDescending`'s parsed row
  set vr := Loop1ReadoutGraph.values v j with hvr
  set cr := ReadoutGraphSemantic.absoluteContext c vr with hcr
  have hcr : ReadoutGraphAssertions.Values cr vr := Loop1ReadoutGraph.absolute_context_values c v j
  have hgr := Loop1ReadoutGraph.geometry v G j hj
  set beta := Loop1ReadoutGraph.beta v tanf j with hbeta
  have I5 := HoareLoop3Coherent.stage_branch [] (Radd ++ B0) [] N (by simp) hB1d (by simp) hNd
    (by simp) (by simp) hNB1 (by simp) S _ _ _ I4' (MxAdm vr beta)
    (fun f f' hag hf ↦ mxAdm_congr v G j hj tanf (Radd ++ B0) memB1 f f' hag hf)
    (fun _ _ x _ ↦ ⟨fun k hk ↦ by
        change k < v "D" at hk
        exact g4_rec v tanf (sp x) (x0 x) (y x) j G (mxBase v j + k) ⟨by omega, by omega⟩,
      fun k hk ↦ Loop1ReadoutGraph.measured_word v G j hj tanf (sp x) (x0 x) (y x) k hk⟩)
    (mxCommand v j) (fun k ↦ mxPhi (v "dlogBase") 3 (v "D") k)
    (fun k ↦ HoareXReadoutInstrument.branch (v "dlogBase") 3 (mxBase v j) (v "D") k)
    (fun k f _ w hw ↦ HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
      (fun i hi ↦ by have := memB1 w hw; omega) (fun i hi ↦ by have := memB1 w hw; omega))
    (fun _ _ _ w hw ↦ absurd hw List.not_mem_nil)
    (fun k hk f _ ↦ HoareLoop3Coherent.keyL_branch _ _ _ _ _
      (by simpa [hN, strideWires] using! hk) f)
    (fun k f f' _ _ hag w hw hwB ↦ branch_pt _ _ _ _ _ _ _ w (hag w hw hwB))
    (fun k f f' _ _ hag ↦ by
      have hph : HoareXReadoutInstrument.phase (v "dlogBase") 3 (v "D") k f =
          HoareXReadoutInstrument.phase (v "dlogBase") 3 (v "D") k f' := by
        unfold HoareXReadoutInstrument.phase
        refine Finset.prod_congr rfl (fun i hi ↦ ?_)
        have := Finset.mem_range.mp hi
        rw [hag (v "dlogBase" + 3 * i) (by omega) (fun h ↦ by have := memB1 _ h; omega)]
      show mxPhi (v "dlogBase") 3 (v "D") k f = mxPhi (v "dlogBase") 3 (v "D") k f'
      unfold mxPhi
      rw [hph])
    (fun f g hf hg ↦ HoareLoop3Coherent.mx_classical F cr vr hcr rfl hgr (Nat.zero_le _) beta
      f g hf hg)
    (fun k hk f g hf hg ↦ congrArg (forgetRest (v "dim") ([] ++ (Radd ++ B0)))
      (HoareLoop3Coherent.mx_pair F cr vr hcr rfl hgr (Nat.zero_le _) beta k
        (by simpa [hN, strideWires] using! hk) f g hf hg))
  rw [List.nil_append, List.nil_append] at I5
  have I5' : BrInv N (Radd ++ B0) S
      (fun M x ↦ a x * mxPhi (v "dlogBase") 3 (v "D") M (g4 v tanf (sp x) (x0 x) (y x) j))
      (fun M x ↦ g5 v tanf (sp x) (x0 x) (y x) j M)
      (c_eval (mxCommand v j) (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv)
        (c_eval (ppCommand v) (c_eval (copyCommand v j) rho))))) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I5 hNd (fun M _ x _ ↦ by simp only [List.length_nil, pow_zero, Nat.div_one])
      (fun M _ x _ q _ ↦ by simp only [List.length_nil, pow_zero, Nat.div_one]; rfl)
  -- stage 6: the vent, keyed on the readout records
  have I6 := stage_keyed N (Radd ++ B0) [] hNd hB1d (by simp) hNB1 (by simp) S _ _ _ I5'
    (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (ventCommand v j aenv)
    (ventPhi v j aenv) id (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hag w hw hwB ↦ hag w hw hwB)
    (fun f f' _ _ hag ↦ by
      have hz (b : Nat) : zph v tanf j b f = zph v tanf j b f' := by
        unfold zph
        refine Finset.prod_congr rfl (fun s hs ↦ ?_)
        have := Finset.mem_range.mp hs
        rw [hag (v "ppBase" + s) (by omega) (fun h ↦ by have := memB1 _ h; omega)]
      unfold ventPhi
      refine Finset.prod_congr rfl (fun b hb ↦ ?_)
      have := Finset.mem_range.mp hb
      rw [hag (mxBase v j + b) (by omega) (fun h ↦ by have := memB1 _ h; omega), hz b])
    (vent_rows v G j hj aenv [] (Radd ++ B0))
  rw [List.nil_append] at I6
  -- stage 7: the release
  have I7 := stage_frames (cb := v "cb") N (Radd ++ B0) Rrel hNd hB1d hRreld hNB1 hNRrel hNc
    hB1c S _ _ _ I6 (RelAdm v j)
    (fun f f' hag hf ↦ by
      have hcan : (HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb"
          f').2 = (HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb"
            f).2 := by
        unfold HoareProductSuperpositionConsume.canonical
        refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
        change i < v "w1" at hi
        change f' (v "addrBase" + i) = f (v "addrBase" + i)
        exact (hag (v "addrBase" + i) (by omega) (fun h ↦ by have := memB1 _ h; omega)).symm
      refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
      · rw [hcan, ← hag (v "ppBase" + s) (by omega) (fun h ↦ by have := memB1 _ h; omega)]
        exact hf.1 s hs
      · rw [← hag q (by omega) (fun h ↦ by have := memB1 _ h; omega)]
        exact hf.2 q h1 h2)
    (fun M _ x _ ↦ ⟨fun s hs ↦ by
        show g5 v tanf (sp x) (x0 x) (y x) j M (v "ppBase" + s) =
          GidneyEkera2021.SemanticProof.ppUpto (HoareProductSuperpositionConsume.canonical
            (Loop1ProductRows.values v j) "cb" (g5 v tanf (sp x) (x0 x) (y x) j M)).2 s (v "w1")
        rw [g5_pp v tanf (sp x) (x0 x) (y x) j M G hj s hs,
          Loop1ProductRows.release_address v G j hj tanf (sp x) (x0 x) (y x) M],
      fun q h1 h2 ↦ g5_rec_off v tanf (sp x) (x0 x) (y x) j M G q ⟨by omega, by omega⟩
        (fun k hk ↦ by omega)⟩)
    (releaseCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) _ (release_frames v G)
    (release_rows v G j hj F c hv (Radd ++ B0))
  have I7' : BrInv N (Rrel ++ (Radd ++ B0)) S
      (fun M x ↦ a x * mxPhi (v "dlogBase") 3 (v "D") M (g4 v tanf (sp x) (x0 x) (y x) j) *
        ventPhi v j aenv (g5 v tanf (sp x) (x0 x) (y x) j M))
      (fun M x ↦ g6 v tanf (sp x) (x0 x) (y x) j M)
      (c_eval (releaseCommand v j) (c_eval (ventCommand v j aenv) (c_eval (mxCommand v j)
        (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv) (c_eval (ppCommand v)
          (c_eval (copyCommand v j) rho))))))) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I7 hNd (fun _ _ x _ ↦ mul_one _)
      (fun M _ x hx q _ ↦ by rw [id, trunc_of_high _ (h5 M x hx)]; rfl)
  -- stage 8: the uncopy
  have I8 := stage_frames (cb := v "cb") N (Rrel ++ (Radd ++ B0)) [] hNd hRB1d (by simp) hNRB1
    (by simp) hNc hRB1c S _ _ _ I7' (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (copyCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) (copyAct v j)
    (copy_frames v G j hj) (copy_rows v G j hj F c (Rrel ++ (Radd ++ B0)))
  rw [List.nil_append] at I8
  -- every branch has weight `√(1/2)^D`: the vent cancels the readout's sign
  set κ : ℂ := (Real.sqrt (1 / 2) : ℂ) ^ v "D" with hκdef
  have I8' : BrInv N (Rrel ++ (Radd ++ B0)) S (fun _ x ↦ κ * a x)
      (fun M x ↦ winAct v tanf (sp x) (x0 x) (y x) j M) _ :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I8 hNd
      (fun M _ x _ ↦ by
        have hc := phase_cancel v tanf (sp x) (x0 x) (y x) j M G hj
        have hvent : ventPhi v j aenv (g5 v tanf (sp x) (x0 x) (y x) j M) =
            ∏ b ∈ Finset.range (v "D"), (if M.testBit b then
              zph v tanf j b (g5 v tanf (sp x) (x0 x) (y x) j M) else 1) := by
          unfold ventPhi
          refine Finset.prod_congr rfl (fun b hb ↦ ?_)
          rw [g5_rec v tanf (sp x) (x0 x) (y x) j M b (Finset.mem_range.mp hb)]
        show a x * mxPhi (v "dlogBase") 3 (v "D") M (g4 v tanf (sp x) (x0 x) (y x) j) *
          ventPhi v j aenv (g5 v tanf (sp x) (x0 x) (y x) j M) * 1 = κ * a x
        rw [hvent]
        unfold mxPhi
        linear_combination (κ * a x) * hc)
      (fun M _ x hx q _ ↦ by rw [trunc_of_high _ (h6 M x hx)]; rfl)
  -- merge the readout branches
  have hκ : (2 ^ N.length : ℂ) * (κ * star κ) = 1 := by
    have hlen : N.length = v "D" := by simp [hN, strideWires]
    have hs : star (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (1 / 2) : ℂ) := Complex.conj_ofReal _
    have hsq : (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast
      ring
    rw [hlen, hκdef, star_pow, hs, ← mul_pow, hsq, ← mul_pow]
    norm_num
  have hmerge := merge_records N (Rrel ++ (Radd ++ B0)) hNd S a κ hκ
    (fun x ↦ lab v tanf (sp x) (x0 x) (y x) (j + 1))
    (fun x _ w hw ↦ by
      have := (memN w).mp hw
      exact lab_rec v tanf (sp x) (x0 x) (y x) (j + 1) G w ⟨by omega, by omega⟩)
    (fun M x ↦ winAct v tanf (sp x) (x0 x) (y x) j M)
    (fun M _ x _ w _ hwN ↦ by
      show winAct v tanf (sp x) (x0 x) (y x) j M w = lab v tanf (sp x) (x0 x) (y x) (j + 1) w
      rw [winAct_lab v tanf (sp x) (x0 x) (y x) j M G hj]
      exact bandOverW_off _ _ _ _ _ (fun i hi ↦ fun h ↦ hwN ((memN w).mpr ⟨by omega, by omega⟩)))
    _ I8'
  have hit : c_eval (iterationCommand v j aenv) rho =
      c_eval (copyCommand v j) (c_eval (releaseCommand v j) (c_eval (ventCommand v j aenv)
        (c_eval (mxCommand v j) (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv)
          (c_eval (ppCommand v) (c_eval (copyCommand v j) rho))))))) := by
    simp only [iterationCommand, c_eval_useq]
  rw [hit]
  refine ⟨I8'.pos, ?_⟩
  rw [← forgetRest_perm (v "dim") (window_perm v G j),
    ← forgetRest_perm (v "dim") (window_perm v G j)]
  exact hmerge

#verify_clean window_step

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
