import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohWindow

/-!
# Core of one `gLoop1` window without its copies

This module proves `window_core`: one window of `gLoop1` without its copies (`coreCommand`), for a caller
that copies the exponent slice into the address register itself. That caller is the window-major prime
lanes of `Gidney2025Fixed`, where one fan-out copies window `j`'s slice into every lane's address
register, each lane runs this core, and one fan-out clears them again. The stages are `window_step`'s
second to seventh (the power product, the table, the placed adder, the X-readout, the vent and the
release), read on the copied label `copyAct v j (lab .. j)`; the window's readout branches merge as
there, into the copied label of window `j + 1`.

## Generality

The label maps are framed at any bound `fb` between the product workspace and the records
(`pp_frames_at`, `table_frames_at`, `adder_frames_at`, `release_frames_at`); a lane frames them at its
program's `top`, below every lane's records. The caller may hold forgotten records `E` of its own (the
other lanes' records) beside the window's, so long as they are outside this prime's record band
(`mxAdm_congr_off`). The copy undoes itself (`copyAct_copyAct`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_succ bandOverW_off)
open FormalRV.QParamSpec.BasisMeasChain (Frames)
open GEWordContract (forgetRest_perm)
open HoareLoop3Coherent (BrInv keyL keyBranch MxAdm mxPhi)
open HoareLoop1Lowering (copyCommand ppCommand tableCommand adderCommand mxCommand ventCommand
  releaseCommand iterationCommand mxBase relBase)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)
open HoareAddNoCarryChain (recsD mem_recsD)
open HoareAddNoCarryLabels (addAct)
open FormalRV.Audit.Gidney2025.TableLoop (tblAll)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct)

/-- a window without its copies -/
noncomputable def coreCommand (v : String → Nat) (j : Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (ppCommand v) (.useq (tableCommand v j aenv) (.useq (adderCommand v j)
    (.useq (mxCommand v j) (.useq (ventCommand v j aenv) (releaseCommand v j)))))

theorem iteration_eval (v : String → Nat) (j : Nat) (aenv : ArrEnv) (rho : DensityMat (v "dim")) :
    c_eval (iterationCommand v j aenv) rho =
      c_eval (copyCommand v j) (c_eval (coreCommand v j aenv) (c_eval (copyCommand v j) rho)) := by
  simp only [iterationCommand, coreCommand, c_eval_useq]

/-! ### The label maps framed at any bound above the product workspace -/

section Frames

variable (v : String → Nat) (G : Geo v) (j : Nat) (fb : Nat)
  (hfb : v "ppBase" + 2 ^ v "w1" ≤ fb)

include G hfb in
theorem pp_frames_at : FramesIn (fun s ↦ fb ≤ s) (ppAct (v "w1") (v "addrBase") (v "ppBase")) :=
  (framesIn_of_frames (LookupPP.Frames_ppAct (v "w1") (v "addrBase") (v "ppBase") G.w_pos
    G.addr_pp)).mono (fun _ hs ↦ le_trans hfb hs)

include G hfb in
theorem table_frames_at (aenv : ArrEnv) : FramesIn (fun s ↦ fb ≤ s) (tblAct v j aenv) := by
  have := G.dlog_addr; have := G.addr_pp
  have hpf : v "ppBase" ≤ fb := le_trans (Nat.le_add_right _ _) hfb
  exact framesIn_of_frames (frames_tblAll _ _ _ _ _ _ _ fb hfb (fun i hi ↦ by omega))

include G hfb in
theorem adder_frames_at : FramesIn (fun s ↦ fb ≤ s) (addAct (v "dlogBase") (v "D" - 2)) := by
  have := G.dlog_addr; have := G.addr_pp; have := G.D2; have := G.w1_pow
  exact framesIn_of_frames (frames_addAct _ _ _ (by omega))

include G hfb in
theorem release_frames_at : FramesIn (fun s ↦ fb ≤ s) (relAct (v "w1") (v "addrBase") (v "ppBase")) :=
  (framesIn_of_frames (GidneyEkera2021.SemanticProof.Frames_relAct (v "w1") (v "addrBase")
    (v "ppBase") G.addr_pp)).mono (fun _ hs ↦ le_trans hfb hs)

end Frames

/-! ### The copy is an involution, and reads nothing the readout writes -/

section Copy

variable (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")

include G hj in
theorem copy_sep : ∀ i k, i < width v j → k < width v j →
    v "expBase" + j * v "w1" + 1 * i ≠ v "addrBase" + 1 * k := by
  have := slice_bound v j G hj; have := G.exp_dlog; have := G.dlog_addr
  intro i k hi hk; omega

theorem copy_inj : ∀ i k, i < width v j → k < width v j → i ≠ k →
    v "addrBase" + 1 * i ≠ v "addrBase" + 1 * k := by
  intro i k _ _ h; omega

include G hj in
/-- the copy undoes itself -/
theorem copyAct_copyAct (f : Nat → Bool) : copyAct v j (copyAct v j f) = f := by
  have hsep := copy_sep v G j hj
  funext q
  unfold copyAct
  by_cases hq : ∃ i, i < width v j ∧ q = v "addrBase" + 1 * i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj v j),
      cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj v j),
      cascActS_off _ _ _ _ _ _ _ (fun k hk h ↦ hsep i k hi hk h)]
    generalize f (v "addrBase" + 1 * i) = a
    generalize f (v "expBase" + j * v "w1" + 1 * i) = b
    cases a <;> cases b <;> rfl
  · push_neg at hq
    rw [cascActS_off _ _ _ _ _ _ q (fun i hi ↦ hq i hi),
      cascActS_off _ _ _ _ _ _ q (fun i hi ↦ hq i hi)]

include G hj in
/-- two labels that agree off a set `N` holding no exponent or address wire copy to labels that
agree off `N` -/
theorem copyAct_congr_off (N : Nat → Prop)
    (hNa : ∀ i, i < width v j → ¬ N (v "addrBase" + 1 * i))
    (hNe : ∀ i, i < width v j → ¬ N (v "expBase" + j * v "w1" + 1 * i))
    (f g : Nat → Bool) (hfg : ∀ q, ¬ N q → f q = g q) (q : Nat) (hq : ¬ N q) :
    copyAct v j f q = copyAct v j g q := by
  have hsep := copy_sep v G j hj
  unfold copyAct
  by_cases ht : ∃ i, i < width v j ∧ q = v "addrBase" + 1 * i
  · obtain ⟨i, hi, rfl⟩ := ht
    rw [cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj v j),
      cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj v j), hfg _ (hNa i hi), hfg _ (hNe i hi)]
  · push_neg at ht
    rw [cascActS_off _ _ _ _ _ _ q (fun i hi ↦ ht i hi),
      cascActS_off _ _ _ _ _ _ q (fun i hi ↦ ht i hi)]
    exact hfg q hq

end Copy

/-! ### The readout's admission, for forgotten records anywhere off the rails and the band -/

theorem mxAdm_congr_off (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")
    (tanf : Nat → Nat) (B : List Nat)
    (hB : ∀ w ∈ B, v "ppBase" + 2 ^ v "w1" ≤ w ∧ (w < mxBase v j ∨ mxBase v j + v "D" ≤ w))
    (f f' : Nat → Bool) (hag : ∀ w, w < v "dim" → w ∉ B → f w = f' w)
    (hf : MxAdm (Loop1ReadoutGraph.values v j) (Loop1ReadoutGraph.beta v tanf j) f) :
    MxAdm (Loop1ReadoutGraph.values v j) (Loop1ReadoutGraph.beta v tanf j) f' := by
  have := G.dlog_addr; have := G.addr_pp; have := G.D2; have hst := G.stride
  have hp2 := Nat.two_pow_pos (v "w1")
  have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
  have hcd : v "cb" + v "W1" * recordStride v ≤ v "dim" := G.cb_dim
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hmx := mxBase_eq v j
  have hlow (w : Nat) (hw : w < v "ppBase" + 2 ^ v "w1") : w ∉ B := fun hm' ↦ by
    have := hB w hm'; omega
  have hband (k : Nat) (hk : k < v "D") : mxBase v j + k ∉ B := fun hm' ↦ by
    have := hB _ hm'; omega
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
    exact hag _ (by omega) (hlow _ (by omega))
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · change k < v "D" at hk
    change f' (mxBase v j + k) = false
    rw [← hag (mxBase v j + k) (by omega) (hband k hk)]
    exact hf.1 k hk
  · change k < v "D" at hk
    change f' (v "dlogBase" + 3 * k) = _
    rw [← hag (v "dlogBase" + 3 * k) (by omega) (hlow _ (by omega)), ← hbeta]
    exact hf.2 k hk

/-! ### The core of one window -/

/-- A retained family of copied window-`j` labels passes through the window's core to the
retained family of copied window-`(j+1)` labels, the window's records forgotten with the older
ones and with the caller's `E`. -/
theorem window_core (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (G : Geo v) (aenv : ArrEnv) (j : Nat) (hj : j < v "W1") (fb : Nat)
    (hfb : v "ppBase" + 2 ^ v "w1" ≤ fb) (hfbc : fb ≤ v "cb") (E : List Nat)
    (hE : ∀ w ∈ E, w < v "dim" ∧ fb ≤ w ∧
      (w < v "cb" ∨ v "cb" + v "W1" * recordStride v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 y : ι → Nat)
    (hsp : ∀ x ∈ S, ∀ q, v "dim" ≤ q → sp x q = false)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (v "dim") (allRecs v j ++ E) rho = forgetRest (v "dim") (allRecs v j ++ E)
      (superOf (v "dim") S a
        (fun x ↦ copyAct v j (lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) j)))) :
    (c_eval (coreCommand v j aenv) rho).PosSemidef ∧
      forgetRest (v "dim") (allRecs v (j + 1) ++ E) (c_eval (coreCommand v j aenv) rho) =
        forgetRest (v "dim") (allRecs v (j + 1) ++ E) (superOf (v "dim") S a
          (fun x ↦ copyAct v j (lab v (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (j + 1)))) := by
  -- the geometry
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.D2
  have hpp := G.pp_cb
  have hst := G.stride
  have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
  have hpf : v "ppBase" ≤ fb := le_trans (Nat.le_add_right _ _) hfb
  have hp2 := Nat.two_pow_pos (v "w1")
  have hcd : v "cb" + v "W1" * recordStride v ≤ v "dim" := G.cb_dim
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hwl := width_le v j
  have hsl := slice_bound v j G hj
  set tanf := arrAt aenv "Tanf" with htanf
  set rb := v "cb" + j * recordStride v with hrb
  have hmx : mxBase v j = rb + (v "D" - 1) := mxBase_eq v j
  have hrl : relBase v j = rb + (2 * v "D" - 1) := relBase_eq v j
  have hjl : j * recordStride v ≤ v "W1" * recordStride v := by omega
  -- the record lists
  set A0 := allRecs v j with hA0def
  set B0 := A0 ++ E with hB0def
  set Radd := recsD rb (v "D" - 2 + 1) with hRadd
  set N := strideWires (mxBase v j) 1 (v "D") with hN
  set Rrel := HoareAddNoCarryCoherent.recs (relBase v j) (lk v) with hRrel
  have memA0 (w : Nat) : w ∈ A0 ↔ v "cb" ≤ w ∧ w < rb := mem_allRecs v G j w
  have memRadd (w : Nat) : w ∈ Radd ↔ rb ≤ w ∧ w < rb + (v "D" - 2 + 1) := mem_recsD _ _ w
  have memN (w : Nat) : w ∈ N ↔ mxBase v j ≤ w ∧ w < mxBase v j + v "D" :=
    FormalRV.QParamSpec.BasisRail.mem_stride1 _ _ w
  have memRrel (w : Nat) : w ∈ Rrel ↔ relBase v j ≤ w ∧ w < relBase v j + lk v := by
    rw [HoareAddNoCarryCoherent.mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨w - relBase v j, by omega, by omega⟩
  -- a forgotten record is above the frame bound and off the window's band
  have memB0 (w : Nat) (hw : w ∈ B0) :
      w < v "dim" ∧ fb ≤ w ∧ (w < rb ∨ relBase v j + lk v ≤ w) := by
    rcases List.mem_append.mp hw with h | h
    · have := (memA0 w).mp h; exact ⟨by omega, by omega, Or.inl (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := hE w h
      exact ⟨h1, h2, by omega⟩
  have memB1 (w : Nat) (hw : w ∈ Radd ++ B0) :
      w < v "dim" ∧ fb ≤ w ∧ (w < mxBase v j ∨ relBase v j + lk v ≤ w) := by
    rcases List.mem_append.mp hw with h | h
    · have := (memRadd w).mp h; exact ⟨by omega, by omega, Or.inl (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := memB0 w h
      exact ⟨h1, h2, by omega⟩
  have hB0d : ∀ w ∈ B0, w < v "dim" := fun w hw ↦ (memB0 w hw).1
  have hB0c : ∀ w ∈ B0, fb ≤ w := fun w hw ↦ (memB0 w hw).2.1
  have hRaddd : ∀ w ∈ Radd, w < v "dim" := fun w hw ↦ by have := (memRadd w).mp hw; omega
  have hB1d : ∀ w ∈ Radd ++ B0, w < v "dim" := fun w hw ↦ (memB1 w hw).1
  have hB1c : ∀ w ∈ Radd ++ B0, fb ≤ w := fun w hw ↦ (memB1 w hw).2.1
  have hNd : ∀ w ∈ N, w < v "dim" := fun w hw ↦ by have := (memN w).mp hw; omega
  have hNc : ∀ w ∈ N, fb ≤ w := fun w hw ↦ by have := (memN w).mp hw; omega
  have hRreld : ∀ w ∈ Rrel, w < v "dim" := fun w hw ↦ by have := (memRrel w).mp hw; omega
  have hNB1 : ∀ w ∈ Radd ++ B0, ∀ q ∈ N, q ≠ w := fun w hw q hq ↦ by
    have := memB1 w hw; have := (memN q).mp hq; omega
  have hNRrel : ∀ w ∈ Rrel, ∀ q ∈ N, q ≠ w := fun w hw q hq ↦ by
    have := (memRrel w).mp hw; have := (memN q).mp hq; omega
  -- a wire of the register, of the window's readout band or of its release band is not forgotten
  have hnB0 (w : Nat) (hw : w < fb ∨ (rb ≤ w ∧ w < relBase v j + lk v)) : w ∉ B0 := fun h ↦ by
    have := memB0 w h; omega
  have hnB1 (w : Nat) (hw : w < fb ∨ (mxBase v j ≤ w ∧ w < relBase v j + lk v)) :
      w ∉ Radd ++ B0 := fun h ↦ by
    have := memB1 w h; omega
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
  -- stage 2: the power product
  have I1 := brInv_start B0 S a (fun x ↦ g1 v tanf (sp x) (x0 x) (y x) j) rho hpos he
  have I2 := stage_frames (cb := fb) [] B0 [] (by simp) hB0d (by simp) (by simp) (by simp)
    (by simp) hB0c S _ _ _ I1 (PpClean v)
    (fun f f' hag hf s hs ↦ by
      rw [← hag (v "ppBase" + s) (by omega) (hnB0 _ (Or.inl (by omega)))]
      exact hf s hs)
    (fun _ _ x _ s hs ↦ g1_pp v tanf (sp x) (x0 x) (y x) j G s hs) (ppCommand v) (fun _ ↦ 1)
    (fun _ _ _ _ _ ↦ rfl) _ (pp_frames_at v G fb hfb) (pp_rows v G j F c hv B0)
  rw [List.nil_append] at I2
  have I2' : BrInv [] B0 S (fun _ ↦ a) (fun _ x ↦ g2 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (ppCommand v) rho) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h1 x hx)]; rfl)
  -- stage 3: the table
  have I3 := stage_frames (cb := fb) [] B0 [] (by simp) hB0d (by simp) (by simp) (by simp)
    (by simp) hB0c S _ _ _ I2' (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (tableCommand v j aenv) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (tblAct v j aenv) (table_frames_at v G j fb hfb aenv) (table_rows v G j aenv B0)
  rw [List.nil_append] at I3
  have I3' : BrInv [] B0 S (fun _ ↦ a) (fun _ x ↦ g3 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (tableCommand v j aenv) (c_eval (ppCommand v) rho)) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I3 (by simp) (fun _ _ x _ ↦ mul_one _)
      (fun _ _ x hx q _ ↦ by rw [trunc_of_high _ (h2 x hx)]; rfl)
  -- stage 4: the placed adder
  have I4 := stage_frames (cb := fb) [] B0 Radd (by simp) hB0d hRaddd (by simp) (by simp)
    (by simp) hB0c S _ _ _ I3' (AdderAdm (v "D" - 2) rb (v "dlogBase"))
    (fun f f' hag hf ↦ ⟨fun k hk ↦ by
        rw [← hag (v "dlogBase" + 3 * k + 2) (by omega) (hnB0 _ (Or.inl (by omega)))]
        exact hf.1 k hk,
      fun k hk ↦ by
        rw [← hag (rb + k) (by omega) (hnB0 _ (Or.inr ⟨by omega, by omega⟩))]
        exact hf.2 k hk⟩)
    (fun _ _ x _ ↦ ⟨g3_clean v tanf (sp x) (x0 x) (y x) j G, fun k hk ↦ by
      rw [g3_off v tanf (sp x) (x0 x) (y x) j G (rb + k) (fun k' hk' ↦ by omega),
        g2_high v tanf (sp x) (x0 x) (y x) j G (rb + k) (by omega),
        g1_off v tanf (sp x) (x0 x) (y x) j (rb + k) (fun i hi ↦ by omega),
        lab_rec v tanf (sp x) (x0 x) (y x) j G (rb + k) ⟨by omega, by omega⟩]⟩)
    (adderCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) _ (adder_frames_at v G fb hfb)
    (adder_rows v G j hj F c B0)
  have I4' : BrInv [] (Radd ++ B0) S (fun _ ↦ a) (fun _ x ↦ g4 v tanf (sp x) (x0 x) (y x) j)
      (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv) (c_eval (ppCommand v) rho))) :=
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
    (fun f f' hag hf ↦ mxAdm_congr_off v G j hj tanf (Radd ++ B0)
      (fun w hw ↦ by have := memB1 w hw; constructor <;> omega) f f' hag hf)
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
        rw [hag (v "dlogBase" + 3 * i) (by omega) (hnB1 _ (Or.inl (by omega)))]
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
        (c_eval (ppCommand v) rho)))) :=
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
        rw [hag (v "ppBase" + s) (by omega) (hnB1 _ (Or.inl (by omega)))]
      unfold ventPhi
      refine Finset.prod_congr rfl (fun b hb ↦ ?_)
      have := Finset.mem_range.mp hb
      rw [hag (mxBase v j + b) (by omega) (hnB1 _ (Or.inr ⟨by omega, by omega⟩)), hz b])
    (vent_rows v G j hj aenv [] (Radd ++ B0))
  rw [List.nil_append] at I6
  -- stage 7: the release
  have I7 := stage_frames (cb := fb) N (Radd ++ B0) Rrel hNd hB1d hRreld hNB1 hNRrel hNc
    hB1c S _ _ _ I6 (RelAdm v j)
    (fun f f' hag hf ↦ by
      have hcan : (HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb"
          f').2 = (HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb"
            f).2 := by
        unfold HoareProductSuperpositionConsume.canonical
        refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
        change i < v "w1" at hi
        change f' (v "addrBase" + i) = f (v "addrBase" + i)
        exact (hag (v "addrBase" + i) (by omega) (hnB1 _ (Or.inl (by omega)))).symm
      refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
      · rw [hcan, ← hag (v "ppBase" + s) (by omega) (hnB1 _ (Or.inl (by omega)))]
        exact hf.1 s hs
      · rw [← hag q (by omega) (hnB1 _ (Or.inr ⟨by omega, by omega⟩))]
        exact hf.2 q h1 h2)
    (fun M _ x _ ↦ ⟨fun s hs ↦ by
        show g5 v tanf (sp x) (x0 x) (y x) j M (v "ppBase" + s) =
          GidneyEkera2021.SemanticProof.ppUpto (HoareProductSuperpositionConsume.canonical
            (Loop1ProductRows.values v j) "cb" (g5 v tanf (sp x) (x0 x) (y x) j M)).2 s (v "w1")
        rw [g5_pp v tanf (sp x) (x0 x) (y x) j M G hj s hs,
          Loop1ProductRows.release_address v G j hj tanf (sp x) (x0 x) (y x) M],
      fun q h1 h2 ↦ g5_rec_off v tanf (sp x) (x0 x) (y x) j M G q ⟨by omega, by omega⟩
        (fun k hk ↦ by omega)⟩)
    (releaseCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) _ (release_frames_at v G fb hfb)
    (release_rows v G j hj F c hv (Radd ++ B0))
  -- every branch has weight `√(1/2)^D`: the vent cancels the readout's sign
  set κ : ℂ := (Real.sqrt (1 / 2) : ℂ) ^ v "D" with hκdef
  have I7' : BrInv N (Rrel ++ (Radd ++ B0)) S (fun _ x ↦ κ * a x)
      (fun M x ↦ g6 v tanf (sp x) (x0 x) (y x) j M)
      (c_eval (releaseCommand v j) (c_eval (ventCommand v j aenv) (c_eval (mxCommand v j)
        (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv) (c_eval (ppCommand v)
          rho)))))) :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I7 hNd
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
      (fun M _ x hx q _ ↦ by rw [id, trunc_of_high _ (h5 M x hx)]; rfl)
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
  -- the readout band holds no exponent or address wire
  have hNa : ∀ i, i < width v j → ¬ (v "addrBase" + 1 * i ∈ N) := fun i hi h ↦ by
    have := (memN _).mp h; omega
  have hNe : ∀ i, i < width v j → ¬ (v "expBase" + j * v "w1" + 1 * i ∈ N) := fun i hi h ↦ by
    have := (memN _).mp h; omega
  have hmerge := merge_records N (Rrel ++ (Radd ++ B0)) hNd S a κ hκ
    (fun x ↦ copyAct v j (lab v tanf (sp x) (x0 x) (y x) (j + 1)))
    (fun x _ w hw ↦ by
      have := (memN w).mp hw
      show copyAct v j (lab v tanf (sp x) (x0 x) (y x) (j + 1)) w = false
      unfold copyAct
      rw [cascActS_off _ _ _ _ _ _ w (fun i hi h ↦ hNa i hi (h ▸ hw))]
      exact lab_rec v tanf (sp x) (x0 x) (y x) (j + 1) G w ⟨by omega, by omega⟩)
    (fun M x ↦ g6 v tanf (sp x) (x0 x) (y x) j M)
    (fun M _ x _ w _ hwN ↦ by
      show g6 v tanf (sp x) (x0 x) (y x) j M w =
        copyAct v j (lab v tanf (sp x) (x0 x) (y x) (j + 1)) w
      have hw6 : g6 v tanf (sp x) (x0 x) (y x) j M =
          copyAct v j (winAct v tanf (sp x) (x0 x) (y x) j M) := by
        unfold winAct
        exact (copyAct_copyAct v G j hj _).symm
      rw [hw6, winAct_lab v tanf (sp x) (x0 x) (y x) j M G hj]
      exact copyAct_congr_off v G j hj (· ∈ N) hNa hNe _ _
        (fun q hq ↦ bandOverW_off _ _ _ _ _ (fun i hi h ↦ hq ((memN q).mpr ⟨by omega, by omega⟩)))
        w hwN)
    _ I7'
  have hcore : c_eval (coreCommand v j aenv) rho =
      c_eval (releaseCommand v j) (c_eval (ventCommand v j aenv) (c_eval (mxCommand v j)
        (c_eval (adderCommand v j) (c_eval (tableCommand v j aenv) (c_eval (ppCommand v)
          rho))))) := by
    simp only [coreCommand, c_eval_useq]
  rw [hcore]
  refine ⟨I7'.pos, ?_⟩
  have hperm : (N ++ (Rrel ++ (Radd ++ B0))).Perm (allRecs v (j + 1) ++ E) := by
    have e : N ++ (Rrel ++ (Radd ++ B0)) = (N ++ (Rrel ++ (Radd ++ A0))) ++ E := by
      simp only [hB0def, List.append_assoc]
    rw [e]
    exact List.Perm.append_right E (window_perm v G j)
  rw [← forgetRest_perm (v "dim") hperm, ← forgetRest_perm (v "dim") hperm]
  exact hmerge

#verify_clean copyAct_copyAct
#verify_clean window_core

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
