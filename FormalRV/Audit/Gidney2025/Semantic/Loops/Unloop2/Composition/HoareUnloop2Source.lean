import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Source
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Coherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2StepSource
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphTransport
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# gUnloop2 source row from its reverse step's parsed row

This module proves the `gUnloop2` source row from the parsed row of its reverse step. The step row is
polarized on clean step labels (`step_on_members`, `step_on_clean`); each trip then acts on the mixed state of
the loop through those pair rows, carried by the retained marginal after forgetting the records of the earlier
trips (`trips`). No callee body is read. `block`, `source_row` and `parsed_contract` give the `gUnloop2` row
on the lowered chain of trips, bound to the literal parsed call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop2Coherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.QParam.ExE (comAsc)
open ResourceProof (gDefs gGadgets)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop2StepCoherent (labS)
open HoareUnloop2StepCoherent (stepRow labSOut)
open Unloop2Row (u2Cell u2W u2M gUnloop2_lower)
open Loop2Arith (unloop2StepNat)
open ReadoutGraphSupport (Meets supported_of_satCells satCells_of_marginal meets_invariant
  marginal_stage evalLin)

/-! ### The step row on pairs of clean step labels -/

theorem labS_cells (dlogBase n cb z x : Nat) (hfit : dlogBase + 3 * (n + 2) ≤ cb) :
    ∀ p ∈ HoareLoop2Coherent.stepCells dlogBase n cb, labS dlogBase n cb z x p.1 = p.2 := by
  intro p hp
  simp only [HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hp
  rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩
  · unfold labS; rw [if_pos (by omega), if_neg (by omega)]
  · unfold labS; rw [if_pos (by omega), if_neg (by omega)]
  · unfold labS; rw [if_neg (by omega), if_pos (by omega)]

theorem labS_stepCanon (dim dlogBase n cb : Nat) (f : Nat → Bool)
    (hf : Meets (HoareLoop2Coherent.stepCells dlogBase n cb) f) (w : Nat) (hw : w < dim) :
    labS dlogBase n cb (HoareLoop2Coherent.stepCanon dim dlogBase n f).1 (HoareLoop2Coherent.stepCanon dim dlogBase n f).2 w = f w := by
  unfold labS HoareLoop2Coherent.stepCanon
  dsimp only
  by_cases hr : dlogBase ≤ w ∧ w < dlogBase + 3 * (n + 2)
  · rw [if_pos hr]
    have hi : (w - dlogBase) / 3 < n + 2 := by omega
    by_cases h1 : (w - dlogBase) % 3 = 1
    · rw [if_pos h1, testBit_bitWord _ _ _ hi]
      congr 1
      omega
    · rw [if_neg h1]
      rcases (by omega : (w - dlogBase) % 3 = 0 ∨ (w - dlogBase) % 3 = 2) with hm | hm
      · have := hf (dlogBase + 3 * ((w - dlogBase) / 3), false) (by
          simp only [HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          exact Or.inl ⟨(w - dlogBase) / 3, hi, Or.inl rfl⟩)
        rw [show dlogBase + 3 * ((w - dlogBase) / 3) = w by omega] at this
        exact this.symm
      · have := hf (dlogBase + 3 * ((w - dlogBase) / 3) + 2, false) (by
          simp only [HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          exact Or.inl ⟨(w - dlogBase) / 3, hi, Or.inr (Or.inl rfl)⟩)
        rw [show dlogBase + 3 * ((w - dlogBase) / 3) + 2 = w by omega] at this
        exact this.symm
  rw [if_neg hr]
  by_cases hc : cb ≤ w ∧ w < cb + (2 * n - 1)
  · rw [if_pos hc]
    have := hf (cb + (w - cb), false) (by
      simp only [HoareLoop2Coherent.stepCells, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨w - cb, by omega, rfl⟩)
    rw [show cb + (w - cb) = w by omega] at this
    exact this.symm
  rw [if_neg hc]
  exact testBit_bitWord _ _ _ hw

theorem stepCanon_labS (dim dlogBase n cb z x : Nat) (hx : x < 2 ^ (n + 2)) :
    HoareLoop2Coherent.stepCanon dim dlogBase n (labS dlogBase n cb z x) =
      (bitWord (labS dlogBase n cb z x) dim, x) := by
  unfold HoareLoop2Coherent.stepCanon
  refine Prod.ext rfl ?_
  apply (bitWord_eq_iff _ _ _ hx).mpr
  intro j hj
  unfold labS
  rw [if_pos (by omega), if_pos (by omega), show (dlogBase + 3 * j + 1 - dlogBase) / 3 = j by
    omega]

/-- The step row on the pair of any two step family members. -/
theorem step_on_members (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareUnloop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareUnloop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    (p q : Nat × Nat) (hp : p ∈ HoareUnloop2StepCoherent.indices dim n)
    (hq : q ∈ HoareUnloop2StepCoherent.indices dim n)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + 2 * n - 1 → w ∈ rs)
    (C : BaseCom dim) (hB : Block stepRow gDefs (F + 4) c dim C) :
    forgetRest dim rs (c_eval C (outerOf dim (labS dlogBase n cb p.1 p.2)
      (labS dlogBase n cb q.1 q.2))) =
      forgetRest dim rs (outerOf dim (labSOut n cl modulus dlogBase cb p.1 p.2)
        (labSOut n cl modulus dlogBase cb q.1 q.2)) := by
  classical
  let canon : Bool → Nat × Nat := fun b ↦ if b then p else q
  let ik : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ i ∈ (Finset.univ : Finset Bool), (LinearMap.proj i).smulRight
      (f_to_vec dim (labS dlogBase n cb (canon i).1 (canon i).2))
  let ok : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ i ∈ (Finset.univ : Finset Bool), (LinearMap.proj i).smulRight
      (f_to_vec dim (labSOut n cl modulus dlogBase cb (canon i).1 (canon i).2))
  have pure (b : Bool → ℂ) := step_on_superposition F c dim n cl modulus dlogBase cb hv h
    Finset.univ b canon (fun i _ ↦ by cases i <;> simp [canon, hp, hq])
    (fun i ↦ labS dlogBase n cb (canon i).1 (canon i).2) (fun _ _ ↦ rfl) rs hrs C hB
  have hc := marginal_pair_of_pure_family C rs ik ok (fun b ↦ by
    simpa only [ik, ok, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      superOf_eq_ket] using pure b) (Pi.single true 1) (Pi.single false 1)
  simpa [ik, ok, canon, outerOf, Fintype.sum_bool, Pi.single_apply] using hc

/-- The step row on the pair of any two clean labels. -/
theorem step_on_clean (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareUnloop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareUnloop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + 2 * n - 1 → w ∈ rs)
    (C : BaseCom dim) (hB : Block stepRow gDefs (F + 4) c dim C)
    (f g : Nat → Bool) (hf : Meets (HoareLoop2Coherent.stepCells dlogBase n cb) f)
    (hg : Meets (HoareLoop2Coherent.stepCells dlogBase n cb) g) :
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs (outerOf dim
        (labSOut n cl modulus dlogBase cb (HoareLoop2Coherent.stepCanon dim dlogBase n f).1
          (HoareLoop2Coherent.stepCanon dim dlogBase n f).2)
        (labSOut n cl modulus dlogBase cb (HoareLoop2Coherent.stepCanon dim dlogBase n g).1
          (HoareLoop2Coherent.stepCanon dim dlogBase n g).2)) := by
  have mem (u : Nat → Bool) : HoareLoop2Coherent.stepCanon dim dlogBase n u ∈ HoareUnloop2StepCoherent.indices dim n :=
    (HoareUnloop2StepCoherent.mem_indices _ _ _).mpr ⟨bitWord_lt _ _, bitWord_lt _ _⟩
  have ef : f_to_vec dim f = f_to_vec dim (labS dlogBase n cb (HoareLoop2Coherent.stepCanon dim dlogBase n f).1
      (HoareLoop2Coherent.stepCanon dim dlogBase n f).2) :=
    f_to_vec_congr _ _ _ (fun w hw ↦
      (labS_stepCanon dim dlogBase n cb f hf w hw).symm)
  have eg : f_to_vec dim g = f_to_vec dim (labS dlogBase n cb (HoareLoop2Coherent.stepCanon dim dlogBase n g).1
      (HoareLoop2Coherent.stepCanon dim dlogBase n g).2) :=
    f_to_vec_congr _ _ _ (fun w hw ↦
      (labS_stepCanon dim dlogBase n cb g hg w hw).symm)
  have hm := step_on_members F c dim n cl modulus dlogBase cb hv h _ _ (mem f) (mem g) rs hrs C hB
  simpa only [outerOf, ef, eg] using hm

/-! ### The trips, one at a time, through the step row on the mixed state -/

open FormalRV.QParamSpec.BasisMxLCFold (bandOffset bandOffset_zero) in
/-- After `k` trips, forgetting the record bands of the trips before `k`, the state is the
family at the `k`-fold step value. Each trip is the step row on the mixed state. -/
theorem trips (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (z x0 : ι → Nat) (hz : ∀ i ∈ S, z i < 2 ^ dim) :
    ∀ k, k ≤ D - cl →
      forgetRest dim (recs cb (bandOffset (u2W cl) k))
        (c_eval (comAsc (u2Cell dim cl modulus dlogBase cb) k)
          (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb 0 (z i, x0 i)))) =
      forgetRest dim (recs cb (bandOffset (u2W cl) k))
        (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb k (z i, x0 i)))
  | 0, _ => by
    show forgetRest dim (recs cb (bandOffset (u2W cl) 0)) (c_eval Com.cskip _) = _
    simp only [bandOffset_zero, recs, List.range_zero, List.map_nil, forgetRest_nil]
    rfl
  | k + 1, hk => by
    have ih := trips c dim D cl modulus dlogBase cb hv h S α z x0 hz k (by omega)
    have hcl := h.cl2; have hclD := h.clD; have hrf := h.records_fit
    have hra := h.records_after
    have hsucc := cbAt_succ cl cb k
    have hband := cbAt_le_band D cl cb (k + 1) hcl hclD hk
    have hcbk : cbAt cl cb k = cb + bandOffset (u2W cl) k := rfl
    have hcbk1 : cbAt cl cb (k + 1) = cb + bandOffset (u2W cl) (k + 1) := rfl
    have hL := step_layout dim D cl modulus dlogBase cb k h (by omega)
    have hLfit := hL.records_after
    have hv1 := stepCtx_values c dim D cl modulus dlogBase cb k hv
    set Bk := recs cb (bandOffset (u2W cl) k) with hBk
    set Bk1 := recs cb (bandOffset (u2W cl) (k + 1)) with hBk1
    have hm : u2M cl k = cl + k - 2 := rfl
    set nk := u2M cl k + 2 with hnk
    set cbk := cbAt cl cb k with hcbkdef
    let Rk := recs cbk (2 * nk - 1)
    have memBk (w : Nat) : w ∈ Bk ↔ cb ≤ w ∧ w < cbk := by
      rw [hBk, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cb, by omega, by omega⟩
    have memBk1 (w : Nat) : w ∈ Bk1 ↔ cb ≤ w ∧ w < cbAt cl cb (k + 1) := by
      rw [hBk1, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cb, by omega, by omega⟩
    have memRk (w : Nat) : w ∈ Rk ↔ cbk ≤ w ∧ w < cbk + (2 * nk - 1) := by
      rw [mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cbk, by omega, by omega⟩
    have hnext : cbAt cl cb (k + 1) = cbk + (2 * nk - 1) := by rw [hsucc]; omega
    have hBkdim : ∀ w ∈ Bk, w < dim := fun w hw ↦ by have := (memBk w).mp hw; omega
    have hRkdim : ∀ w ∈ Rk, w < dim := fun w hw ↦ by have := (memRk w).mp hw; omega
    let M : ι → Nat → Bool := fun i ↦ labU D cl modulus dlogBase cb k (z i, x0 i)
    let sigma := c_eval (comAsc (u2Cell dim cl modulus dlogBase cb) k)
      (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb 0 (z i, x0 i)))
    let wt : ι × ι → ℂ := fun p ↦ α p.1 * star (α p.2)
    have he : forgetRest dim Bk sigma = forgetRest dim Bk
        (∑ p ∈ S ×ˢ S, wt p • outerOf dim (M p.1) (M p.2)) := by
      rw [← Shor.ProgramAdapters.CircPairRail.superOf_pairs]
      exact ih
    let L := HoareLoop2Coherent.stepCells dlogBase nk cbk
    have hLdim : ∀ p ∈ L, p.1 < dim := by
      intro p hp
      simp only [L, HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
    have hdis : ∀ p ∈ L, ∀ w ∈ Bk, p.1 ≠ w := by
      intro p hp w hw
      have := (memBk w).mp hw
      simp only [L, HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
    have hmem : ∀ i ∈ S, Meets L (M i) := by
      intro i hi p hp
      show labU D cl modulus dlogBase cb k (z i, x0 i) p.1 = p.2
      rw [labU_is_step dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)]
      exact labS_cells dlogBase nk cbk _ _ hLfit p hp
    have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Meets L (M p.1) ∧ Meets L (M p.2) :=
      fun p hp _ ↦ ⟨hmem p.1 (Finset.mem_product.mp hp).1, hmem p.2 (Finset.mem_product.mp hp).2⟩
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
    have hsigma := supported_of_satCells L hLdim sigma
      (satCells_of_marginal Bk hBkdim L hLdim hdis sigma hpos (S ×ˢ S) wt
        (fun p ↦ M p.1) (fun p ↦ M p.2) he hmeet)
    let pi : (Nat → Bool) → Nat → Bool := fun u ↦
      labSOut nk cl modulus dlogBase cbk (HoareLoop2Coherent.stepCanon dim dlogBase nk u).1
        (HoareLoop2Coherent.stepCanon dim dlogBase nk u).2
    have hkeep : ∀ u, Meets L u → ∀ w ∈ Bk, pi u w = u w := by
      intro u _ w hw
      have := (memBk w).mp hw
      show labS dlogBase nk cbk _ _ w = u w
      unfold labS
      rw [if_neg (by omega), if_neg (by omega)]
      exact testBit_bitWord _ _ _ (by omega)
    have hpi : ∀ u v, Meets L u → Meets L v → (∀ w, w < dim → w ∉ Bk → u w = v w) →
        ∀ w, w < dim → w ∉ Bk → pi u w = pi v w := by
      intro u v _ _ hag w hw hwr
      have hx : bitWord (fun i ↦ u (dlogBase + 3 * i + 1)) (nk + 2) =
          bitWord (fun i ↦ v (dlogBase + 3 * i + 1)) (nk + 2) :=
        bitWord_congr _ _ (nk + 2) (fun i hi ↦ hag _ (by omega) (fun hm ↦ by
          have := (memBk _).mp hm; omega))
      show labS dlogBase nk cbk (bitWord u dim)
          (unloop2StepNat cl modulus (bitWord (fun i ↦ u (dlogBase + 3 * i + 1)) (nk + 2)) nk) w =
        labS dlogBase nk cbk (bitWord v dim)
          (unloop2StepNat cl modulus (bitWord (fun i ↦ v (dlogBase + 3 * i + 1)) (nk + 2)) nk) w
      rw [hx]
      unfold labS
      split_ifs <;> first | rfl |
        (rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]; exact hag w hw hwr)
    have rows : ∀ u v, Meets L u → Meets L v →
        forgetRest dim (Rk ++ Bk) (evalLin (u2Cell dim cl modulus dlogBase cb k)
          (outerOf dim u v)) =
          forgetRest dim (Rk ++ Bk) ((fun _ _ ↦ (1 : ℂ)) u v • outerOf dim (pi u) (pi v)) := by
      intro u v hu hv0
      rw [one_smul]
      exact step_on_clean 0 (stepCtx c cl cb k) dim nk cl modulus dlogBase cbk hv1 hL (Rk ++ Bk)
        (fun w h1 h2 ↦ List.mem_append_left _ ((memRk w).mpr ⟨h1, by omega⟩)) _
        (HoareUnloop2StepCoherent.block 0 (stepCtx c cl cb k) dim nk cl modulus dlogBase cbk hv1)
        u v hu hv0
    have hstage := marginal_stage Bk Rk hBkdim hRkdim (Meets L)
      (meets_invariant Bk L hLdim hdis) (evalLin (u2Cell dim cl modulus dlogBase cb k))
      (fun _ _ ↦ (1 : ℂ)) pi hkeep hpi (fun _ _ _ _ _ _ _ _ _ ↦ rfl) rows sigma hsigma
      (S ×ˢ S) wt (fun p ↦ M p.1) (fun p ↦ M p.2) hmeet he
    have hfin : ∀ i ∈ S, pi (M i) = labU D cl modulus dlogBase cb (k + 1) (z i, x0 i) := by
      intro i hi
      rw [← labSOut_is_next dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)]
      have hM := labU_is_step dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)
      have hc : HoareLoop2Coherent.stepCanon dim dlogBase nk (M i) =
          (bitWord (M i) dim, valU D cl modulus (x0 i) k % 2 ^ (nk + 2)) := by
        show HoareLoop2Coherent.stepCanon dim dlogBase nk (labU D cl modulus dlogBase cb k (z i, x0 i)) = _
        conv_lhs => rw [hM]
        rw [stepCanon_labS dim dlogBase nk cbk _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)), ← hM]
      show labSOut nk cl modulus dlogBase cbk (HoareLoop2Coherent.stepCanon dim dlogBase nk (M i)).1
        (HoareLoop2Coherent.stepCanon dim dlogBase nk (M i)).2 = _
      rw [hc]
    have hsub : ∀ w ∈ Rk ++ Bk, w ∈ Bk1 := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := (memRk w).mp hw; exact (memBk1 w).mpr ⟨by omega, by omega⟩
      · have := (memBk w).mp hw; exact (memBk1 w).mpr ⟨by omega, by omega⟩
    have hfit : ∀ w ∈ Rk ++ Bk, w < dim := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hRkdim w hw
      · exact hBkdim w hw
    show forgetRest dim Bk1 (c_eval (u2Cell dim cl modulus dlogBase cb k) sigma) = _
    rw [← forgetRest_absorb_subset dim _ Bk1 hsub hfit
      (c_eval (u2Cell dim cl modulus dlogBase cb k) sigma)]
    change forgetRest dim Bk1 (forgetRest dim (Rk ++ Bk)
      (evalLin (u2Cell dim cl modulus dlogBase cb k) sigma)) = _
    rw [hstage, forgetRest_absorb_subset dim _ Bk1 hsub hfit, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
    obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
    rw [mul_one, hfin p.1 h1p, hfin p.2 h2p]

/-! ### The prepared row, the block, the parsed contract -/

open FormalRV.QParamSpec.BasisMxLCFold (bandOffset) in
theorem prepared (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb) :
    PreparedAt loopRow gDefs (fuel F D cl) c dim (command dim D cl modulus dlogBase cb) := by
  have hcl := h.cl2; have hclD := h.clD
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [source_fields.1] at ha
  cases Option.some.inj ha
  rw [source_fields.1, source_fields.2]
  change satisfiesKetStab gDefs (fuel F D cl) c dim (family output) _
  unfold satisfiesKetStab
  change forgetRest dim _ _ = forgetRest dim _ (PreparedState gDefs (fuel F D cl) c dim
    { ket := family output })
  rw [family_density (fuel F D cl) c dim D cl modulus dlogBase cb hv input rfl,
    family_density (fuel F D cl) c dim D cl modulus dlogBase cb hv output rfl]
  have hin : ∀ p ∈ indices dim D,
      basisOf gDefs (fuel F D cl) (contextI c p) input (fun _ ↦ false) =
        labU D cl modulus dlogBase cb 0 (p.1, p.2) := by
    intro p hp
    rw [mem_indices] at hp
    exact input_basis F (contextI c p) dim D cl modulus dlogBase cb
      (contextI_values c dim D cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x0 c p) hp.1
  have hout : ∀ p ∈ indices dim D,
      basisOf gDefs (fuel F D cl) (contextI c p) output (fun _ ↦ false) =
        labU D cl modulus dlogBase cb (D - cl) (p.1, p.2) := by
    intro p hp
    rw [mem_indices] at hp
    rw [output_basis (fuel F D cl) (contextI c p) dim D cl modulus dlogBase cb
      (contextI_values c dim D cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x0 c p) hp.1]
    unfold labU
    rw [valU_last D cl modulus p.2 hclD]
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hin, FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hout]
  set B := recs cb (bandOffset (u2W cl) (D - cl)) with hB
  have ht : forgetRest dim B (c_eval (command dim D cl modulus dlogBase cb)
      (superOf dim (indices dim D) (amplitude c dim)
        (fun p ↦ labU D cl modulus dlogBase cb 0 (p.1, p.2)))) =
      forgetRest dim B (superOf dim (indices dim D) (amplitude c dim)
        (fun p ↦ labU D cl modulus dlogBase cb (D - cl) (p.1, p.2))) :=
    trips c dim D cl modulus dlogBase cb hv h (indices dim D) (amplitude c dim)
      (fun p ↦ p.1) (fun p ↦ p.2) (fun p hp ↦ ((mem_indices dim D p).mp hp).1) (D - cl) le_rfl
  set rsOut := restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) with hrs
  have hlay := cbAt_layout cl cb (D - cl) hcl
  have hcb : cbAt cl cb (D - cl) = cb + bandOffset (u2W cl) (D - cl) := rfl
  have hsub : ∀ w ∈ B, w ∈ rsOut := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := (mem_recs _ _ _).mp hw
    exact records_rest (fuel F D cl) c dim D cl modulus dlogBase cb hv h _ (by omega)
      (by have : (D - cl) * (2 * cl + (D - cl) - 2) = (D - cl) * (D + cl - 2) := by congr 1; omega
          omega)
  have hfit : ∀ w ∈ B, w < dim := fun w hw ↦ restWires_lt _ _ w (hsub w hw)
  rw [← forgetRest_absorb_subset dim B rsOut hsub hfit, ht,
    forgetRest_absorb_subset dim B rsOut hsub hfit]

/-- THE `gUnloop2` ROW: its parsed binder, `requires`, `assumes` and `ensures`, on the
lowered chain of trips, from the reverse step row -/
theorem block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    Block loopRow gDefs (fuel F D cl) c dim (command dim D cl modulus dlogBase cb) := by
  unfold Block
  rw [binders_shape]
  intro α hr
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires (fuel F D cl) cc dim D cl modulus dlogBase cb hvc hr
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine PreparedAt.block_of_avoids loopRow gDefs (fuel F D cl) cc _ { ket := family input }
    { ket := family output } source_fields.1 source_fields.2 rfl rfl (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (prepared F cc dim D cl modulus dlogBase cb hvc h)
  · rw [family_mem (fuel F D cl) cc dim D cl modulus dlogBase cb hvc _ _
      (fun a e ↦ output_wires (fuel F D cl) _ dim D cl modulus dlogBase cb
        (ctxC_values cc dim D cl modulus dlogBase cb hvc a e) h.clD h2)] at hq
    rw [family_mem (fuel F D cl) cc dim D cl modulus dlogBase cb hvc _ _
      (fun a e ↦ input_wires (fuel F D cl) _ dim D cl modulus dlogBase cb
        (ctxC_values cc dim D cl modulus dlogBase cb hvc a e) h.clD h2)]
    simp only [HoareLoop2Coherent.inputList, HoareLoop2Coherent.outputList, List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all (fuel F D cl) cc dim D cl modulus dlogBase cb hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- The `gUnloop2` source row at the lowered chain of trips. -/
theorem source_row (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    SourceRow loopRow gDefs (fuel F D cl) c dim (command dim D cl modulus dlogBase cb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (block F c dim D cl modulus dlogBase cb hv)

/-- the discharged row is bound to the literal parsed call (the lowering needs the trip count
`D - cl` to be a genuine count: `2 ≤ cl ≤ D`, the first two conjuncts of the row) -/
theorem parsed_contract (F G : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (env : VarEnv) (hv : Values c dim D cl modulus dlogBase cb) (hcl : 2 ≤ cl) (hclD : cl ≤ D) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 28) env
        (Circ.call "gUnloop2" [.lit D, .lit cl, .lit modulus, .lit dlogBase, .lit cb]
          .idM)).toBaseCom [] dim env 0 = some C ∧
      SourceRow loopRow gDefs (fuel F D cl) c dim C ∧ loopRow.outcomes = Outcomes.none :=
  ⟨_, gUnloop2_lower dim D cl modulus dlogBase cb G hcl hclD env env,
    source_row F c dim D cl modulus dlogBase cb hv, rfl⟩

#verify_clean labS_cells
#verify_clean labS_stepCanon
#verify_clean stepCanon_labS
#verify_clean step_on_members
#verify_clean step_on_clean
#verify_clean trips
#verify_clean prepared
#verify_clean block
#verify_clean source_row
#verify_clean parsed_contract

end FormalRV.Audit.Gidney2025.HoareUnloop2Coherent
