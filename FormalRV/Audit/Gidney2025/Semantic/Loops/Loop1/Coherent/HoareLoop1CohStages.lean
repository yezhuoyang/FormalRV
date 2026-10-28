import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohAdder
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1ProductRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyRows
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease

/-!
# Stages of a `gLoop1` window as branch-invariant stages

This module reads the stages of a `gLoop1` window as branch-invariant stages. Each callee is read through
its parsed row on every family of labels it admits: the copy and uncopy `cxCascade` (`copy_rows`),
`powerProduct` (`pp_rows`), the placed `gidneyAddNoCarry` (`adder_rows`) and `powerProductRelease`
(`release_rows`); the table and the vent are the parent's own statements (`table_rows`, `vent_rows`).
Every label map commutes with writes to the record region (`frames_*`), so the stage conditions hold on
the labels cut to the register (`stage_frames`, `rows_of_reading`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisMeasChain (Frames Frames_comp)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA Frames_cxA Frames_ccxA Frames_relA)
open GEWordContract (forgetRest_perm)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv keyL keyBranch stage_plain)
open HoareLoop1Lowering (copyCommand ppCommand tableCommand adderCommand mxCommand ventCommand
  releaseCommand iterationCommand mxBase relBase zRow)
open HoareLoop1CopyContract (width)
open HoareAddNoCarryLabels (addAct fwdAct fwdFold casFold revAct revAct0 revActI revPre0
  revPreI revFold)
open HoareAddNoCarryChain (recsD mem_recsD)
open HoareAddNoCarryRow (Vals)
open FormalRV.Audit.Gidney2025.TableLoop (tblAll tblOuter tblInner)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto)

/-! ### The label maps commute with writes to the record region -/

section Frames

theorem frames_fwdAct (off k B : Nat) (h : off + 3 * (k + 1) + 2 < B) :
    Frames B (fwdAct off k) := by
  cases k with
  | zero =>
    exact Frames_comp B _ (cxA (off + 2) (off + 4))
      (Frames_comp B (ccxA (off + 0) (off + 1) (off + 2)) (cxA (off + 2) (off + 3))
        (Frames_ccxA B _ _ _ (by omega) (by omega) (by omega))
        (Frames_cxA B _ _ (by omega) (by omega)))
      (Frames_cxA B _ _ (by omega) (by omega))
  | succ J =>
    exact Frames_comp B _
      (cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1)))
      (Frames_comp B _ (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1)))
        (Frames_comp B
          (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)))
          (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2)))
          (Frames_ccxA B _ _ _ (by omega) (by omega) (by omega))
          (Frames_cxA B _ _ (by omega) (by omega)))
        (Frames_cxA B _ _ (by omega) (by omega)))
      (Frames_cxA B _ _ (by omega) (by omega))

theorem frames_revAct0 (off B : Nat) (h : off + 5 ≤ B) : Frames B (revAct0 off) :=
  Frames_comp B _ (relA (off + 2))
    (Frames_comp B (cxA (off + 2) (off + 4)) (cxA (off + 2) (off + 3))
      (Frames_cxA B _ _ (by omega) (by omega)) (Frames_cxA B _ _ (by omega) (by omega)))
    (Frames_relA B _ (by omega))

theorem frames_revActI (off I B : Nat) (h : off + 3 * (I + 1) + 2 < B) :
    Frames B (revActI off I) :=
  Frames_comp B _ (relA (off + (3 * I + 2)))
    (Frames_comp B _ (cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2)))
      (Frames_comp B (cxA (off + (3 * I + 2)) (off + (3 * (I + 1) + 1)))
        (cxA (off + (3 * I + 2)) (off + (3 * (I + 1))))
        (Frames_cxA B _ _ (by omega) (by omega)) (Frames_cxA B _ _ (by omega) (by omega)))
      (Frames_cxA B _ _ (by omega) (by omega)))
    (Frames_relA B _ (by omega))

theorem frames_addAct (off J B : Nat) (h : off + 3 * (J + 2) ≤ B) : Frames B (addAct off J) := by
  have hfwd : Frames B (fwdFold off (J + 1)) :=
    LookupPP.Frames_foldl B (fun k g ↦ fwdAct off k g) (J + 1)
      (fun k hk ↦ frames_fwdAct off k B (by omega))
  have hcas : Frames B (casFold off (J + 2)) :=
    LookupPP.Frames_foldl B (fun k g ↦ cxA (off + 3 * k) (off + (3 * k + 1)) g) (J + 2)
      (fun k hk ↦ Frames_cxA B _ _ (by omega) (by omega))
  have hrev : Frames B (revFold off J (J + 1)) := by
    refine LookupPP.Frames_foldl B (fun k g ↦ revAct off J k g) (J + 1) (fun k hk ↦ ?_)
    intro g s b hs
    show revAct off J k (update g s b) = update (revAct off J k g) s b
    unfold revAct
    split_ifs
    · exact frames_revAct0 off B (by omega) g s b hs
    · exact frames_revActI off (J - k) B (by omega) g s b hs
  exact Frames_comp B _ (revFold off J (J + 1))
    (Frames_comp B (fwdFold off (J + 1)) (casFold off (J + 2)) hfwd hcas) hrev

theorem frames_tblAll (tanf : Nat → Nat) (tOff ppBase posBase posStride W A B : Nat)
    (hpp : ppBase + A ≤ B) (hpos : ∀ j, j < W → posBase + posStride * j < B) :
    Frames B (tblAll tanf tOff ppBase posBase posStride W A) := by
  refine LookupPP.Frames_foldl B (fun S g ↦ tblOuter tanf tOff ppBase posBase posStride W S g) A
    (fun S hS ↦ ?_)
  refine LookupPP.Frames_foldl B (fun j g ↦ tblInner tanf tOff ppBase posBase posStride S j g) W
    (fun j hj ↦ ?_)
  intro g s b hs
  have := hpos j hj
  show tblInner tanf tOff ppBase posBase posStride S j (update g s b) =
    update (tblInner tanf tOff ppBase posBase posStride S j g) s b
  unfold tblInner
  split_ifs
  · rw [update_neq g s _ b (by omega), update_neq g s (ppBase + S) b (by omega)]
    exact update_comm g s _ b _ (by omega)
  · rfl

theorem frames_cascActS (B cB cS tB tS m : Nat) (hB : 0 < B) (hc : ∀ i, i < m → cB + cS * i < B)
    (ht : ∀ i, i < m → tB + tS * i < B) (hne : ∀ i, i < m → cB + cS * i ≠ tB + tS * i) :
    Frames B (cascActS cB cS tB tS m) :=
  ConstAdders.Frames_of_wellTyped B _ (ascGate_wellTyped _ hB m
    (fun k hk ↦ ⟨hc k hk, ht k hk, hne k hk⟩))

end Frames

/-! ### Stages read on the labels cut to the register -/

theorem superOf_trunc {dim : Nat} {ι : Type} (S : Finset ι) (a : ι → ℂ) (F : ι → Nat → Bool) :
    superOf dim S a (fun x ↦ trunc dim (F x)) = superOf dim S a F := by
  unfold superOf
  simp only [outerOf_trunc]

/-- Stage rows from a reading on every family of admitted labels, on the cut labels. -/
theorem rows_of_reading {dim : Nat} (C : BaseCom dim) (R B : List Nat)
    (Adm : (Nat → Bool) → Prop) (φ : (Nat → Bool) → ℂ) (π₀ : (Nat → Bool) → Nat → Bool)
    (hread : ∀ (b : Bool → ℂ) (Fm : Bool → Nat → Bool), (∀ z, Adm (Fm z)) →
      forgetRest dim R (c_eval C (superOf dim Finset.univ b Fm)) =
        forgetRest dim R (superOf dim Finset.univ (fun z ↦ b z * φ (Fm z))
          (fun z ↦ π₀ (Fm z))))
    (hAdmT : ∀ f, Adm f → Adm (trunc dim f)) (hφT : ∀ f, φ (trunc dim f) = φ f) :
    ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) •
          outerOf dim (π₀ (trunc dim f)) (π₀ (trunc dim g))) := by
  intro f g hf hg
  refine HoareLoop3Coherent.rows_of_two C R B Adm φ (fun f ↦ π₀ (trunc dim f))
    (fun f g hf hg b ↦ ?_) f g hf hg
  have e := hread b (fun z ↦ trunc dim (HoareLoop3Coherent.two f g z))
    (fun z ↦ hAdmT _ (by cases z <;> assumption))
  rw [superOf_trunc] at e
  simp only [hφT] at e
  exact e

/-- A stage whose map commutes with writes to the records, read on the cut labels. -/
theorem stage_frames {dim cb : Nat} {ι : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
    (hWc : ∀ w ∈ W, cb ≤ w) (hBc : ∀ w ∈ B, cb ≤ w)
    (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B S amp lab rho)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f')
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, Adm (lab m x))
    (C : BaseCom dim) (φ : (Nat → Bool) → ℂ)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) → φ f = φ f')
    (π₀ : (Nat → Bool) → Nat → Bool) (hπ : FramesIn (fun s ↦ cb ≤ s) π₀)
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) •
          outerOf dim (π₀ (trunc dim f)) (π₀ (trunc dim g)))) :
    BrInv W (R ++ B) S (fun m x ↦ amp m x * φ (lab m x))
      (fun m x ↦ π₀ (trunc dim (lab m x))) (c_eval C rho) :=
  stage_plain W B R hW hB hR hWB hWR S amp lab rho I Adm hAdm hlab C φ
    (fun f ↦ π₀ (trunc dim f))
    (fun f _ w hw ↦ keep_of_framesIn B hB _ hBc π₀ hπ f w hw)
    (fun f _ w hw ↦ keep_of_framesIn W hW _ hWc π₀ hπ f w hw)
    (fun f f' _ _ hag w _ hw ↦ pi_of_framesIn B hB _ hBc π₀ hπ f f' hag w hw) hφ rows

#verify_clean rows_of_reading
#verify_clean stage_frames

/-! ### The callee and parent stages of window `j` -/

section Window

variable (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")

/-- the copy's (and the uncopy's) label action -/
noncomputable def copyAct : (Nat → Bool) → Nat → Bool :=
  cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1 (width v j)

include G hj in
theorem copy_frames : FramesIn (fun s ↦ v "cb" ≤ s) (copyAct v j) := by
  have := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := width_le v j; have := G.w1_pow; have := G.D2
  exact framesIn_of_frames (frames_cascActS _ _ _ _ _ _ (by omega)
    (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by omega))

include G hj in
/-- the copy (and uncopy) stage rows, from the `cxCascade` row on every family -/
theorem copy_rows (F : Nat) (c : Ctx) (B : List Nat) :
    ∀ f g, True → True →
      forgetRest (v "dim") ([] ++ B) (c_eval (copyCommand v j) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf (v "dim") (copyAct v j (trunc (v "dim") f))
            (copyAct v j (trunc (v "dim") g))) :=
  rows_of_reading (copyCommand v j) [] B (fun _ ↦ True) (fun _ ↦ 1) (copyAct v j)
    (fun b Fm _ ↦ by
      rw [forgetRest_nil, forgetRest_nil, Loop1CopyRows.copy_from_source F c v G j hj]
      simp only [mul_one]
      rfl)
    (fun _ _ ↦ trivial) (fun _ ↦ rfl)

/-- the product workspace is clean -/
def PpClean (f : Nat → Bool) : Prop := ∀ s, s < 2 ^ v "w1" → f (v "ppBase" + s) = false

include G in
theorem pp_frames : FramesIn (fun s ↦ v "cb" ≤ s) (ppAct (v "w1") (v "addrBase") (v "ppBase")) :=
  (framesIn_of_frames (LookupPP.Frames_ppAct (v "w1") (v "addrBase") (v "ppBase") G.w_pos
    G.addr_pp)).mono (fun _ hs ↦ le_trans G.pp_cb hs)

include G j in
/-- the power-product stage rows, from the `powerProduct` row on every clean family -/
theorem pp_rows (F : Nat) (c : Ctx) (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (B : List Nat) :
    ∀ f g, PpClean v f → PpClean v g →
      forgetRest (v "dim") ([] ++ B) (c_eval (ppCommand v) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf (v "dim") (ppAct (v "w1") (v "addrBase") (v "ppBase") (trunc (v "dim") f))
            (ppAct (v "w1") (v "addrBase") (v "ppBase") (trunc (v "dim") g))) := by
  have := G.pp_cb; have := G.cb_dim
  exact rows_of_reading (ppCommand v) [] B (PpClean v) (fun _ ↦ 1)
    (ppAct (v "w1") (v "addrBase") (v "ppBase"))
    (fun b Fm hF ↦ by
      rw [forgetRest_nil, forgetRest_nil]
      refine (HoareProductActionConsume.compute_on_action F (Loop1ProductRows.context c v j)
          (Loop1ProductRows.values v j) (Loop1ProductRows.context_values c v j hv) G.w_pos
          G.addr_pp (by change v "ppBase" + 2 ^ v "w1" ≤ v "dim"; omega) Finset.univ b Fm
          (fun z _ s hs ↦ hF z s hs) (ppCommand v)
          (HoareLeafContracts.powerProduct_block F (Loop1ProductRows.context c v j)
            (Loop1ProductRows.values v j) (Loop1ProductRows.context_values c v j hv))).trans ?_
      simp only [mul_one]
      rfl)
    (fun f hf s hs ↦ by
      rw [trunc_lt (dim := v "dim") (q := v "ppBase" + s) f (by omega)]; exact hf s hs)
    (fun _ ↦ rfl)

/-- the table's label action -/
noncomputable def tblAct (aenv : ArrEnv) : (Nat → Bool) → Nat → Bool :=
  tblAll (arrAt aenv "Tanf") (v "tOff" + j * 2 ^ v "w1") (v "ppBase") (v "dlogBase") 3 (v "D")
    (2 ^ v "w1")

include G in
theorem table_frames (aenv : ArrEnv) : FramesIn (fun s ↦ v "cb" ≤ s) (tblAct v j aenv) := by
  have := G.dlog_addr; have := G.addr_pp
  have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
  exact framesIn_of_frames (frames_tblAll _ _ _ _ _ _ _ (v "cb") G.pp_cb
    (fun i hi ↦ by omega))

include G in
/-- the table stage rows: the parent's own inline `CX` statements -/
theorem table_rows (aenv : ArrEnv) (B : List Nat) :
    ∀ f g, True → True →
      forgetRest (v "dim") ([] ++ B) (c_eval (tableCommand v j aenv) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf (v "dim") (tblAct v j aenv (trunc (v "dim") f))
            (tblAct v j aenv (trunc (v "dim") g))) :=
  rows_of_reading (tableCommand v j aenv) [] B (fun _ ↦ True) (fun _ ↦ 1) (tblAct v j aenv)
    (fun b Fm _ ↦ by
      rw [forgetRest_nil, forgetRest_nil, table_step v aenv Finset.univ b G j Fm]
      simp only [mul_one]
      rfl)
    (fun _ _ ↦ trivial) (fun _ ↦ rfl)

/-- the placed adder's call context: its `n`, `cb` and `dim` -/
def adderRowCtx (c : Ctx) : Ctx :=
  ((c.withVar "n" (v "D" : ℂ)).withVar "cb" ((v "cb" + j * HoareLoop1LookupContract.recordStride v
    : Nat) : ℂ)).withVar "dim" (v "dim" : ℂ)

include G in
theorem adder_frames :
    FramesIn (fun s ↦ v "cb" ≤ s) (addAct (v "dlogBase") (v "D" - 2)) := by
  have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.D2; have := G.w1_pow
  exact framesIn_of_frames (frames_addAct _ _ _ (by omega))

include G hj in
/-- the adder stage rows, from the placed `gidneyAddNoCarry` row at `dlogBase` -/
theorem adder_rows (F : Nat) (c : Ctx) (B : List Nat) :
    ∀ f g, AdderAdm (v "D" - 2) (v "cb" + j * HoareLoop1LookupContract.recordStride v)
        (v "dlogBase") f →
      AdderAdm (v "D" - 2) (v "cb" + j * HoareLoop1LookupContract.recordStride v)
        (v "dlogBase") g →
      forgetRest (v "dim")
          (recsD (v "cb" + j * HoareLoop1LookupContract.recordStride v) (v "D" - 2 + 1) ++ B)
          (c_eval (adderCommand v j) (outerOf (v "dim") f g)) =
        forgetRest (v "dim")
          (recsD (v "cb" + j * HoareLoop1LookupContract.recordStride v) (v "D" - 2 + 1) ++ B)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (v "dim") (addAct (v "dlogBase") (v "D" - 2) (trunc (v "dim") f))
              (addAct (v "dlogBase") (v "D" - 2) (trunc (v "dim") g))) := by
  intro f g hf hg
  have hD2 : v "D" - 2 + 2 = v "D" := by have := G.D2; omega
  have hm : (j + 1) * HoareLoop1LookupContract.recordStride v ≤
      v "W1" * HoareLoop1LookupContract.recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hst := G.stride
  have hlay : v "dlogBase" + 3 * v "D" ≤ v "cb" + j * HoareLoop1LookupContract.recordStride v ∧
      v "cb" + j * HoareLoop1LookupContract.recordStride v + (v "D" - 1) ≤ v "dim" := by
    have := G.dlog_addr; have := G.addr_pp; have := G.cb_dim
    have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
    constructor <;> omega
  set cb := v "cb" + j * HoareLoop1LookupContract.recordStride v with hcbdef
  have hn : (adderRowCtx v j c).lookupVar "n" = (v "D" : ℂ) := by
    unfold adderRowCtx
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide),
      lookupVar_withVar_shadows]
  have hcb : (adderRowCtx v j c).lookupVar "cb" = (cb : ℂ) := by
    unfold adderRowCtx
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]
  have hd : (adderRowCtx v j c).lookupVar "dim" = (v "dim" : ℂ) := lookupVar_withVar_shadows _ _ _
  have hvals : Vals (adderRowCtx v j c) (v "dim") (v "D" - 2 + 2) cb :=
    ⟨hd, by rw [hD2]; exact hn, hcb⟩
  have hp := adder_label_pair F (v "dim") (v "D" - 2) cb (v "dlogBase") (adderRowCtx v j c)
    hvals (fun off ↦ ConstAdders.addNoCarryComAt (v "dim") off (v "D") cb)
    (HoareAddNoCarry.block F (v "dim") (v "D") cb (adderRowCtx v j c) hn hcb hd)
    (by have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.cb_dim
        have := G.D2; omega)
    (by rw [hD2]; exact hlay.1) (by have := hlay.2; omega) f g hf hg
  rw [FormalRV.QParamSpec.Hoare.forgetRest_append, FormalRV.QParamSpec.Hoare.forgetRest_append]
  change forgetRest (v "dim") B (forgetRest (v "dim") (recsD cb (v "D" - 2 + 1))
    (c_eval (ConstAdders.addNoCarryComAt (v "dim") (v "dlogBase") (v "D") cb)
      (outerOf (v "dim") f g))) = _
  rw [hp, star_one, mul_one, one_smul]

/-- the vent's phase on a label: each set readout record applies its `Z` row -/
noncomputable def ventPhi (aenv : ArrEnv) (f : Nat → Bool) : ℂ :=
  ∏ b ∈ Finset.range (v "D"),
    if f (mxBase v j + b) then zph v (arrAt aenv "Tanf") j b f else 1

include G hj in
/-- the vent's first `n` rows on any family whose records read `m` -/
theorem vent_family (aenv : ArrEnv) (m : Nat) {ι : Type} (S : Finset ι) (β : ι → ℂ)
    (Fm : ι → Nat → Bool)
    (hF : ∀ x ∈ S, ∀ b, b < v "D" → Fm x (mxBase v j + b) = m.testBit b) :
    ∀ n, n ≤ v "D" →
      c_eval ((List.range n).foldl (fun acc b ↦ Com.useq acc
          (Com.meas (mxBase v j + b) (zRow v j aenv b) Com.cskip)) Com.cskip)
        (superOf (v "dim") S β Fm) =
      superOf (v "dim") S (fun x ↦ β x * ∏ b ∈ Finset.range n,
          (if m.testBit b then zph v (arrAt aenv "Tanf") j b (Fm x) else 1)) Fm := by
  intro n
  induction n with
  | zero =>
    intro _
    show superOf (v "dim") S β _ = _
    refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
    simp
  | succ n ih =>
    intro hn
    have := G.pp_cb; have := G.w1_pow; have := G.cb_dim; have := G.stride; have := G.D2
    have hmul : (j + 1) * HoareLoop1LookupContract.recordStride v ≤
        v "W1" * HoareLoop1LookupContract.recordStride v := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega),
      cif_phase_superOf (v "dim") S _ _ (mxBase v j + n) (by rw [mxBase_eq]; omega)
        (zRow v j aenv n) (zph v (arrAt aenv "Tanf") j n) (zRow_pair v aenv G j n)
        (m.testBit n) (fun x hx ↦ hF x hx n (by omega))]
    refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
    dsimp only
    rw [Finset.prod_range_succ, mul_assoc]

/-- a readout record word's bits -/
theorem key_bit (a n m : Nat) (f : Nat → Bool) (h : keyL (strideWires a 1 n) f = m) (b : Nat)
    (hb : b < n) : f (a + b) = m.testBit b := by
  have hl : b < (strideWires a 1 n).length := by simpa [strideWires] using hb
  have e := congrArg (fun k ↦ Nat.testBit k b) h
  simp only [keyL] at e
  rw [testBit_bitWord _ _ _ hl] at e
  have hget : (strideWires a 1 n).getD b 0 = a + b := by
    simp [strideWires, List.getD_eq_getElem?_getD, hb]
  rw [hget] at e
  exact e

include G hj in
/-- the vent's keyed rows: on a pair of labels reading one record word, the vent is the
diagonal phase `ventPhi` -/
theorem vent_rows (aenv : ArrEnv) (R B : List Nat) :
    ∀ m < 2 ^ (strideWires (mxBase v j) 1 (v "D")).length, ∀ f g, True → True →
      keyL (strideWires (mxBase v j) 1 (v "D")) f = m →
      keyL (strideWires (mxBase v j) 1 (v "D")) g = m →
      forgetRest (v "dim") (R ++ B) (c_eval (ventCommand v j aenv) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") (R ++ B) ((ventPhi v j aenv f * star (ventPhi v j aenv g)) •
          outerOf (v "dim") (id f) (id g)) := by
  intro m _ f g _ _ hkf hkg
  have hbit (u : Nat → Bool) (hu : keyL (strideWires (mxBase v j) 1 (v "D")) u = m) :
      ∀ b, b < v "D" → u (mxBase v j + b) = m.testBit b := key_bit _ _ _ u hu
  have hphi (u : Nat → Bool) (hu : keyL (strideWires (mxBase v j) 1 (v "D")) u = m) :
      ventPhi v j aenv u = ∏ b ∈ Finset.range (v "D"),
        (if m.testBit b then zph v (arrAt aenv "Tanf") j b u else 1) := by
    unfold ventPhi
    refine Finset.prod_congr rfl (fun b hb ↦ ?_)
    rw [hbit u hu b (Finset.mem_range.mp hb)]
  have hp := ReadoutGraphSupport.pair_of_two_family
    (ReadoutGraphSupport.evalLin (ventCommand v j aenv)) LinearMap.id f g id id
    (ventPhi v j aenv) (fun b ↦ by
      have e := vent_family v G j hj aenv m Finset.univ b (fun z ↦ if z then g else f)
        (fun z _ b' hb' ↦ by cases z; exacts [hbit f hkf b' hb', hbit g hkg b' hb'])
        (v "D") le_rfl
      rw [LinearMap.id_apply]
      change c_eval (ventCommand v j aenv)
          (superOf (v "dim") Finset.univ b (fun z ↦ if z then g else f)) =
        superOf (v "dim") Finset.univ (fun z ↦ b z * ventPhi v j aenv (if z then g else f))
          (fun z ↦ if z then g else f)
      unfold ventCommand
      rw [e]
      refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ _ _ _ _ (fun z _ ↦ ?_)
      cases z
      · simp only [Bool.false_eq_true, if_false]
        rw [hphi f hkf]
      · simp only [if_true]
        rw [hphi g hkg])
  change c_eval (ventCommand v j aenv) (outerOf (v "dim") f g) =
    (ventPhi v j aenv f * star (ventPhi v j aenv g)) • outerOf (v "dim") f g at hp
  rw [hp]
  rfl

/-- the release's admission: the one-hot products of the address and a clean record band -/
def RelAdm (f : Nat → Bool) : Prop :=
  (∀ s, s < 2 ^ v "w1" → f (v "ppBase" + s) =
    ppUpto (HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb" f).2
      s (v "w1")) ∧
  ∀ q, relBase v j ≤ q → q < relBase v j + lk v → f q = false

include G in
theorem release_frames :
    FramesIn (fun s ↦ v "cb" ≤ s) (relAct (v "w1") (v "addrBase") (v "ppBase")) :=
  (framesIn_of_frames (GidneyEkera2021.SemanticProof.Frames_relAct (v "w1") (v "addrBase")
    (v "ppBase") G.addr_pp)).mono (fun _ hs ↦ le_trans G.pp_cb hs)

include G hj in
/-- the release stage rows, from the `powerProductRelease` row on every admitted family -/
theorem release_rows (F : Nat) (c : Ctx) (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (B : List Nat) :
    ∀ f g, RelAdm v j f → RelAdm v j g →
      forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (relBase v j) (lk v) ++ B)
          (c_eval (releaseCommand v j) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (relBase v j) (lk v) ++ B)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (v "dim") (relAct (v "w1") (v "addrBase") (v "ppBase") (trunc (v "dim") f))
              (relAct (v "w1") (v "addrBase") (v "ppBase") (trunc (v "dim") g))) := by
  obtain ⟨hsep, hcb, hfit⟩ := Loop1ProductRows.geometry v G j hj
  have hrel : relBase v j + lk v ≤ v "dim" := hfit
  have hpc : v "ppBase" + 2 ^ v "w1" ≤ relBase v j := hcb
  have hcan (f : Nat → Bool) :
      HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb"
          (trunc (v "dim") f) =
        HoareProductSuperpositionConsume.canonical (Loop1ProductRows.values v j) "cb" f := by
    unfold HoareProductSuperpositionConsume.canonical
    have := G.dlog_addr; have := G.addr_pp
    have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
    have hcd : v "cb" ≤ v "dim" := le_trans (Nat.le_add_right _ _) G.cb_dim
    congr 1
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < relBase v j at hi
      exact trunc_lt (dim := v "dim") (q := i) f (by omega)
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < v "w1" at hi
      exact trunc_lt (dim := v "dim") (q := v "addrBase" + i) f (by omega)
  have hT : ∀ f, RelAdm v j f → RelAdm v j (trunc (v "dim") f) := by
    intro f hf
    have hpc : v "ppBase" ≤ v "cb" := le_trans (Nat.le_add_right _ _) G.pp_cb
    refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
    · rw [trunc_lt (dim := v "dim") (q := v "ppBase" + s) f (by omega), hcan f]
      exact hf.1 s hs
    · rw [trunc_lt (dim := v "dim") (q := q) f (by omega)]
      exact hf.2 q h1 h2
  exact rows_of_reading (releaseCommand v j) _ B (RelAdm v j) (fun _ ↦ 1)
    (relAct (v "w1") (v "addrBase") (v "ppBase"))
    (fun b Fm hF ↦ by
      simp only [mul_one]
      apply Loop1ProductRows.records_marginal (Loop1ProductRows.values v j) hfit
      exact HoareProductSpectatorAction.release_on_action F (Loop1ProductRows.context c v j)
        (Loop1ProductRows.values v j) (Loop1ProductRows.context_values c v j hv) hsep hcb hfit
        (releaseCommand v j)
        (HoarePowerProductRelease.block F (Loop1ProductRows.context c v j)
          (Loop1ProductRows.values v j) (Loop1ProductRows.context_values c v j hv))
        Finset.univ b Fm (fun z _ s hs ↦ (hF z).1 s hs) (fun z _ q h1 h2 ↦ (hF z).2 q h1 h2))
    hT (fun _ ↦ rfl)

end Window

#verify_clean frames_addAct
#verify_clean copy_rows
#verify_clean pp_rows
#verify_clean table_rows
#verify_clean adder_rows
#verify_clean vent_rows
#verify_clean release_rows

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
