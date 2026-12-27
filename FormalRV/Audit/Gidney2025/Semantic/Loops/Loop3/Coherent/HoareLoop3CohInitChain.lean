import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohInitStage

/-!
# First three calls of the coherent gLoop3 row as branch stages

This module runs the coherent `gLoop3` row's first three calls as three plain branch stages on the parsed
input family. The main theorem `init_chain` shows that the state after copy, lookup and uncopy satisfies the
branch invariant with no record written, the lookup's release records forgotten, and labels `labR (oldN 0)`;
`cp_lab0_adm` shows that the copied input label is admitted by the lookup.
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
open FormalRV.QParamSpec.BasisCascade (cascActS cascActS_at cascActS_off)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareUnloop3Coherent (oldN)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-! ### Congruences -/

/-- A branch invariant is kept when labels agree below `dim` and amplitudes agree. -/
theorem BrInv.congr {dim : Nat} {ι : Type} {W B : List Nat} {S : Finset ι}
    {amp amp' : Nat → ι → ℂ} {lab lab' : Nat → ι → Nat → Bool} {rho : DensityMat dim}
    (I : BrInv W B S amp lab rho) (hW : ∀ w ∈ W, w < dim)
    (ha : ∀ m x, amp m x = amp' m x)
    (hl : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ q, q < dim → lab m x q = lab' m x q) :
    BrInv W B S amp' lab' rho := by
  refine ⟨I.pos, I.cl, fun m hm ↦ ?_, fun m hm x hx ↦ ?_⟩
  · rw [I.br m hm]
    congr 1
    exact HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ ha m x)
      (fun x hx q hq ↦ hl m hm x hx q hq)
  · rw [← keyL_congr W _ _ (fun q hq ↦ hl m hm x hx q (hW q hq))]
    exact I.key m hm x hx

/-- A cascade map reads its argument below `dim` only. -/
theorem cascActS_congr (u : String → Nat) (hg : HoareCascadeContract.Geometry u)
    (K : List Nat) (hK : ∀ i < u "n", u "cBase" + u "cStride" * i ∉ K)
    (f f' : Nat → Bool) (hag : ∀ w, w < u "dim" → w ∉ K → f w = f' w)
    (w : Nat) (hw : w < u "dim") (hwK : w ∉ K) :
    cascActS (u "cBase") (u "cStride") (u "tBase") (u "tStride") (u "n") f w =
      cascActS (u "cBase") (u "cStride") (u "tBase") (u "tStride") (u "n") f' w := by
  by_cases ht : ∃ j < u "n", w = u "tBase" + u "tStride" * j
  · obtain ⟨j, hj, rfl⟩ := ht
    rw [cascActS_at _ _ _ _ f _ j hj hg.separated (fun i k hi hk hne ↦ by
        have := hg.target_stride
        intro he; exact hne (Nat.eq_of_mul_eq_mul_left this (Nat.add_left_cancel he))),
      cascActS_at _ _ _ _ f' _ j hj hg.separated (fun i k hi hk hne ↦ by
        have := hg.target_stride
        intro he; exact hne (Nat.eq_of_mul_eq_mul_left this (Nat.add_left_cancel he))),
      hag _ hw hwK, hag _ (hg.control_fit j hj) (hK j hj)]
  · push Not at ht
    rw [cascActS_off _ _ _ _ f _ _ ht, cascActS_off _ _ _ _ f' _ _ ht, hag w hw hwK]

#verify_clean BrInv.congr
#verify_clean cascActS_congr

/-! ### The chain -/

section chain
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The copied input label is admitted by the lookup. -/
theorem cp_lab0_adm (z d : Nat) : LkAdm v (cpMap v (lab0 v z d)) := by
  have e5 := h.address_product; have e6 := h.product_records; have e4 := h.helper_address
  have e3 := h.residue_helper; have e1 := h.dlog_residue
  have e10 := h.local_before_persistent
  have hloc : v "cb" ≤ HoareLoop3Layout.localEnd v := by
    unfold HoareLoop3Layout.localEnd; omega
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hrec : HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v) ≤ spanN v := by
    show 2 ^ (2 * v "w3") - 2 * v "w3" - 1 ≤ _
    unfold spanN; omega
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [cpMap, cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · rw [cpMap, cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]

/-- The input family after copy, lookup and uncopy. -/
theorem init_chain (a : Idx → ℂ) :
    BrInv [] (lkRecs v ++ []) (S0 v) (fun _ ↦ a)
      (fun _ p ↦ labR v (oldN T (v "w3") (v "i") p.2 0) p.1 p.2)
      (c_eval (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v))
        (c_eval (HoareLookupContract.command (HoareLoop3InitCalls.lookupValues v)
          (arrAt aenv "Tanf"))
          (c_eval (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v))
            (superOf (v "dim") (S0 v) a (fun p ↦ lab0 v p.1 p.2))))) := by
  have hg := HoareLoop3InitCalls.copy_geometry v h
  have e5 := h.address_product; have e6 := h.product_records; have e4 := h.helper_address
  have e3 := h.residue_helper; have e1 := h.dlog_residue; have e2 := h.dlog_windows
  have e7 := h.outer_count
  have h2w : 2 * v "w3" ≤ v "W3a" * v "w3" := Nat.mul_le_mul_right _ e7
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have e9 := h.product_fit
  have hL := HoareLoop3InitCalls.lookup_layout v h
  have hLr : v "cb" + HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v) ≤ v "dim" :=
    hL.records_fit
  have hnil : ∀ w ∈ ([] : List Nat), w < v "dim" := fun w hw ↦ absurd hw List.not_mem_nil
  have hdnil : ∀ w ∈ ([] : List Nat), ∀ q ∈ ([] : List Nat), q ≠ w :=
    fun w hw ↦ absurd hw List.not_mem_nil
  have hlkd : ∀ w ∈ lkRecs v, w < v "dim" := by
    intro w hw
    rw [lkRecs, mem_recs] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    omega
  have hlkd' : ∀ w ∈ lkRecs v ++ [], w < v "dim" := by simpa using! hlkd
  have hlkW : ∀ w ∈ lkRecs v ++ [], ∀ q ∈ ([] : List Nat), q ≠ w :=
    fun w _ q hq ↦ absurd hq List.not_mem_nil
  have hrow1 := rows_of_exact (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v))
    ([] : List Nat) (fun _ ↦ True) (fun _ ↦ 1) (cpMap v) (fun f g _ _ ↦ by
      rw [cx_pair_gen F c _ hg f g, star_one, mul_one, one_smul]; rfl)
  -- the copy
  have I1 := stage_plain [] [] [] hnil hnil hnil hdnil hdnil (S0 v) (fun _ ↦ a)
    (fun _ p ↦ lab0 v p.1 p.2) _ (brInv_input (S0 v) a (fun p ↦ lab0 v p.1 p.2))
    (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v)) (fun _ ↦ 1) (cpMap v)
    (fun _ _ w hw ↦ absurd hw List.not_mem_nil) (fun _ _ w hw ↦ absurd hw List.not_mem_nil)
    (fun f f' _ _ hag w hw hwn ↦ cascActS_congr _ hg [] (fun _ _ ↦ List.not_mem_nil) f f'
      hag w hw hwn) (fun _ _ _ _ _ ↦ rfl) hrow1
  -- the lookup
  have I2 := stage_plain [] ([] ++ []) (lkRecs v) hnil hnil hlkd hdnil
    (fun w _ q hq ↦ absurd hq List.not_mem_nil) (S0 v) _ _ _ I1 (LkAdm v)
    (fun f f' hag hf ↦ ⟨fun j hj ↦ by rw [← hag _ (by omega) List.not_mem_nil]; exact hf.1 j hj,
      fun j hj ↦ by rw [← hag _ (by omega) List.not_mem_nil]; exact hf.2 j hj⟩)
    (fun _ _ x _ ↦ cp_lab0_adm F c v hv h aenv ht T hT hold x.1 x.2)
    (HoareLookupContract.command (HoareLoop3InitCalls.lookupValues v) (arrAt aenv "Tanf"))
    (fun _ ↦ 1) (lkOut v aenv)
    (fun _ _ w hw ↦ absurd hw List.not_mem_nil) (fun _ _ w hw ↦ absurd hw List.not_mem_nil)
    (fun f f' _ _ hag w _ _ ↦ by
      have hc : HoareLookupConsume.canonical (HoareLoop3InitCalls.lookupValues v) f =
          HoareLookupConsume.canonical (HoareLoop3InitCalls.lookupValues v) f' := by
        unfold HoareLookupConsume.canonical
        congr 1
        · exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun j hj ↦
            hag j hj List.not_mem_nil)
        · congr 1
          · exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun j hj ↦
              hag _ (by
                change j < 2 * v "w3" at hj; change v "addrBase" + j < v "dim"; omega)
                List.not_mem_nil)
          · exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun j hj ↦
              hag _ (by
                change j < v "ell" + 1 at hj; change v "resBase" + 1 + 3 * j < v "dim"; omega)
                List.not_mem_nil)
      unfold lkOut
      rw [hc])
    (fun _ _ _ _ _ ↦ rfl) (lk_rows F c v h aenv ht ([] ++ []))
  -- the uncopy
  have hrow3 := rows_of_exact (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v))
    (lkRecs v ++ ([] ++ [])) (fun _ ↦ True) (fun _ ↦ 1) (cpMap v) (fun f g _ _ ↦ by
      rw [cx_pair_gen F c _ hg f g, star_one, mul_one, one_smul]; rfl)
  have hK : ∀ i < HoareLoop3StepUse.copyValues v "n",
      HoareLoop3StepUse.copyValues v "cBase" + HoareLoop3StepUse.copyValues v "cStride" * i
        ∉ lkRecs v ++ ([] ++ []) := by
    intro i hi hm
    change i < 2 * v "w3" at hi
    simp only [List.append_nil, lkRecs, mem_recs] at hm
    obtain ⟨k, _, hk⟩ := hm
    change v "dlogBase" + 1 + 3 * i = v "cb" + k at hk
    omega
  have I3 := stage_plain [] (lkRecs v ++ ([] ++ [])) [] hnil (by simpa using! hlkd) hnil
    (fun w _ q hq ↦ absurd hq List.not_mem_nil) hdnil (S0 v) _ _ _ I2 (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (HoareCascadeContract.command (HoareLoop3StepUse.copyValues v)) (fun _ ↦ 1) (cpMap v)
    (fun f _ w hw ↦ by
      simp only [List.append_nil, lkRecs, mem_recs] at hw
      obtain ⟨k, _, rfl⟩ := hw
      exact cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by omega))
    (fun _ _ w hw ↦ absurd hw List.not_mem_nil)
    (fun f f' _ _ hag w hw hwn ↦ cascActS_congr _ hg _ hK f f' hag w hw hwn)
    (fun _ _ _ _ _ ↦ rfl) hrow3
  refine I3.congr hnil (fun _ _ ↦ by simp) (fun m _ x _ q hq ↦ ?_)
  exact init_labels F c v hv h aenv ht T hT hold x.1 x.2 q hq

end chain

#verify_clean cp_lab0_adm
#verify_clean init_chain

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
