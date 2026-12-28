import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4AccAvoidance
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs

/-!
# Framed gLoop4Step row consumed by a caller

This module consumes the framed `gLoop4Step` row from a caller: on any superposition of its members
(`framed_on_family`), on the pair of any two members (`framed_on_members`), and on the pair of any
two labels meeting its cells with an accumulator below the modulus (`framed_on_clean`). Only the
row's parsed binders, `requires`, `assumes` and `ensures` are read. `stepCellsL` are the cells a
caller's label must meet, `canonOf` its row index, and `state_meets_cells` shows that a basis label
meeting the step's input cells meets them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open ResourceProof (gL4StepReq gL4Req)

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs)
open HoareLoop4Admission (stepSize)
open HoareLoop4StepCoherent (lab0 onRail)
open HoareLoop4StepContract (contribution)
open HoareLoop1Contract (ampCtx ampCtx_values)
open HoareConstAddConsume (superOf_reindex)
open ReadoutGraphSupport (Meets)
open HoareLoop1CopyCells (wordCells)
open scoped BigOperators ComplexOrder

theorem rowEnc_injective (v : String → Nat) (p q : HoareLoop4Family.Index) (hp : p ∈ rowIdx v)
    (hq : q ∈ rowIdx v) (he : rowEnc v p = rowEnc v q) : p = q := by
  obtain ⟨hp1, hp2, hp3⟩ := (mem_rowIdx v p).mp hp
  obtain ⟨hq1, hq2, hq3⟩ := (mem_rowIdx v q).mp hq
  unfold rowEnc at he
  have h1 : p.1 = q.1 := by
    have hm := congrArg (· % 2 ^ v "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using hm
  have h2 : p.2.1 + 2 ^ (v "ell" + 1) * p.2.2 = q.2.1 + 2 ^ (v "ell" + 1) * q.2.2 := by
    rw [h1] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  have h3 : p.2.1 = q.2.1 := by
    have hm := congrArg (· % 2 ^ (v "ell" + 1)) h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using hm
  have h4 : p.2.2 = q.2.2 := by
    rw [h3] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h2)
  exact Prod.ext h1 (Prod.ext h3 h4)

/-- A caller's amplitudes summed over the members carried to one row index. -/
noncomputable def rowFiber (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → HoareLoop4Family.Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ rowEnc v (canon i) = m), α i

theorem rowFiber_encode (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → HoareLoop4Family.Index) (hcan : ∀ i ∈ S, canon i ∈ rowIdx v)
    (p : HoareLoop4Family.Index) (hp : p ∈ rowIdx v) :
    rowFiber v S α canon (rowEnc v p) = ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold rowFiber
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, rowEnc_injective v _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

theorem familyAll_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c (v "dim") { ket := familyAll w } =
      superOf (v "dim") (rowIdx v) (rowAmp c v)
        (fun p ↦ basisOf gDefs F (HoareLoop4Family.context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [familyAll_vector F c v hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

theorem prepared_rowFamily (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → HoareLoop4Family.Index)
    (hcan : ∀ i ∈ S, canon i ∈ rowIdx v) (label : ι → Nat → Bool)
    (hlab : ∀ i ∈ S, basisOf gDefs F
      (HoareLoop4Family.context (ampCtx c v (rowFiber v S α canon)) (canon i))
      w (fun _ ↦ false) = label i) :
    PreparedState gDefs F (ampCtx c v (rowFiber v S α canon)) (v "dim") { ket := familyAll w } =
      superOf (v "dim") S α label := by
  rw [familyAll_density F _ v (ampCtx_values c v hv _) w hw]
  rw [superOf_reindex (v "dim") S (rowIdx v) α label
    (fun p ↦ basisOf gDefs F (HoareLoop4Family.context (ampCtx c v (rowFiber v S α canon)) p) w
      (fun _ ↦ false)) canon hcan hlab]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change (ampCtx c v (rowFiber v S α canon)).lookupAmp "α" (rowEnc v p) = _
  simp only [ampCtx, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true]
  exact rowFiber_encode v S α canon hcan p hp

/-- The member labels of the framed row: entry and exit. -/
def inLab (v : String → Nat) (p : HoareLoop4Family.Index) : Nat → Bool :=
  lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1

def outLab (T : Tables) (v : String → Nat) (p : HoareLoop4Family.Index) : Nat → Bool :=
  lab0 v (fun q ↦ p.1.testBit q) ((p.2.2 + contribution T v p.2.1) % v "trunc") p.2.1

/-- The framed row on any superposition of its members, forgetting any wires past its record
band. -/
theorem framed_on_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → HoareLoop4Family.Index)
    (hcan : ∀ i ∈ S, canon i ∈ rowIdx v) (rs : List Nat)
    (hrs : ∀ w ∈ stepBand v, w ∈ rs) (hrsd : ∀ w ∈ rs, w < v "dim")
    (C : BaseCom (v "dim")) (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α (fun i ↦ inLab v (canon i)))) =
      forgetRest (v "dim") rs (superOf (v "dim") S α (fun i ↦ outLab T v (canon i))) := by
  let g := rowFiber v S α canon
  let cc := ampCtx c v g
  have hv' := ampCtx_values c v hv g
  have hr : SProp'.holds gDefs (fuel F v) cc ResourceProof.gL4StepReq.requires := by
    exact hpre g
  have h := layout v (guard_of_requires F cc v hv' hr)
  have hBA : BlockAt gL4StepReq gDefs (fuel F v) cc (v "dim") C := by
    unfold Block at hB
    rw [HoareLoop4Window.source_binders] at hB
    exact hB (v "i") (by rw [valN_toN (valN_var _ _ _ _ _ (hv "P"))]; exact hi) g (hpre g)
  have hin : PreparedState gDefs (fuel F v) cc (v "dim") { ket := inKet } =
      superOf (v "dim") S α (fun i ↦ inLab v (canon i)) := by
    apply prepared_rowFamily _ c v hv _ rfl S α canon hcan
    intro i hmem
    have hp := (mem_rowIdx v _).mp (hcan i hmem)
    have hc := HoareLoop4Family.context_values cc v (canon i) hv'
    rw [in_basis _ _ (HoareLoop4Family.values v (canon i)) hc
      (HoareLoop4Family.values_layout v (canon i) h) (canon i).1 (hc "z") hp.1]
    rfl
  have hout : PreparedState gDefs (fuel F v) cc (v "dim") { ket := outKet } =
      superOf (v "dim") S α (fun i ↦ outLab T v (canon i)) := by
    apply prepared_rowFamily _ c v hv _ rfl S α canon hcan
    intro i hmem
    have hp := (mem_rowIdx v _).mp (hcan i hmem)
    have hc := HoareLoop4Family.context_values cc v (canon i) hv'
    have hl := HoareLoop4Family.values_layout v (canon i) h
    rw [out_basis _ _ (HoareLoop4Family.values v (canon i)) hc hl (canon i).1 (hc "z") hp.1]
    have ha := HoareLoop4StepContract.accumulator_value F _ (HoareLoop4Family.values v (canon i))
      hc hl.trunc_pos T hT
    have hf : fuel F (HoareLoop4Family.values v (canon i)) = fuel F v := rfl
    rw [hf] at ha
    rw [ha]
    rfl
  have hA : AssertionHolds gDefs (fuel F v) cc (v "dim") gL4StepReq.assumes
      (superOf (v "dim") S α (fun i ↦ inLab v (canon i))) := by
    rw [framed_assumes]
    apply satisfiesKetStab_of_eq
    exact hin.symm
  have hE := hBA _ hA
  rw [framed_ensures] at hE
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs (fuel F v) cc outKet)) _ =
    forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs (fuel F v) cc outKet))
      (PreparedState gDefs (fuel F v) cc (v "dim") { ket := outKet }) at hE
  rw [out_rest _ cc v hv' h, hout] at hE
  have hsub : ∀ w ∈ HoareAddNoCarryCoherent.recs (v "cb") (stepSize v), w ∈ rs :=
    fun w hw ↦ hrs w hw
  have hfit : ∀ w ∈ HoareAddNoCarryCoherent.recs (v "cb") (stepSize v), w < v "dim" :=
    fun w hw ↦ hrsd w (hsub w hw)
  rw [← forgetRest_absorb_subset (v "dim") _ rs hsub hfit, hE,
    forgetRest_absorb_subset (v "dim") _ rs hsub hfit]

/-- The framed row on the pair of any two members. -/
theorem framed_on_members (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    (p q : HoareLoop4Family.Index) (hp : p ∈ rowIdx v) (hq : q ∈ rowIdx v)
    (rs : List Nat) (hrs : ∀ w ∈ stepBand v, w ∈ rs) (hrsd : ∀ w ∈ rs, w < v "dim")
    (C : BaseCom (v "dim")) (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") rs (c_eval C (outerOf (v "dim") (inLab v p) (inLab v q))) =
      forgetRest (v "dim") rs (outerOf (v "dim") (outLab T v p) (outLab T v q)) := by
  classical
  let canon : Bool → HoareLoop4Family.Index := fun b ↦ if b then p else q
  let ik : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ i ∈ (Finset.univ : Finset Bool), (LinearMap.proj i).smulRight
      (f_to_vec (v "dim") (inLab v (canon i)))
  let ok : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ i ∈ (Finset.univ : Finset Bool), (LinearMap.proj i).smulRight
      (f_to_vec (v "dim") (outLab T v (canon i)))
  have pure (b : Bool → ℂ) := framed_on_family F c v hv T hT hi hpre Finset.univ b canon
    (fun i _ ↦ by cases i <;> simp [canon, hp, hq]) rs hrs hrsd C hB
  have hc := marginal_pair_of_pure_family C rs ik ok (fun b ↦ by
    simpa only [ik, ok, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      superOf_eq_ket] using pure b) (Pi.single true 1) (Pi.single false 1)
  simpa [ik, ok, canon, outerOf, Fintype.sum_bool, Pi.single_apply] using hc

/-- The cells a caller's label must meet for the framed row: the helper rails, address, product
band and record band clear, and the residue's bits past `ell` clear. -/
def stepCellsL (v : String → Nat) : List (Nat × Bool) :=
  wordCells (v "accBase") 3 (v "f" + 1) 0 ++ wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 ++
    zeroBandCells (v "addrBase") (v "w4") ++ zeroBandCells (v "ppBase") (2 ^ v "w4") ++
    zeroBandCells (v "cb") (stepSize v) ++
    (List.range (v "W4" * v "w4" - (v "ell" + 1))).map
      (fun t ↦ (v "resBase" + 1 + 3 * (v "ell" + 1 + t), false))

/-- A label's row index: its register word, residue and accumulator. -/
noncomputable def canonOf (v : String → Nat) (u : Nat → Bool) : HoareLoop4Family.Index :=
  (bitWord u (v "dim"), bitWord (fun k ↦ u (v "resBase" + 1 + 3 * k)) (v "ell" + 1), accW v u)

theorem canon_mem (v : String → Nat) (u : Nat → Bool) (hacc : accW v u < v "trunc") :
    canonOf v u ∈ rowIdx v :=
  (mem_rowIdx v _).mpr ⟨bitWord_lt _ _, bitWord_lt _ _, hacc⟩

/-- A label meeting the row's cells is its row member's entry label on the register. -/
theorem inLab_canon (v : String → Nat) (h : Layout v) (u : Nat → Bool)
    (hu : Meets (stepCellsL v) u) (w : Nat) (hw : w < v "dim") :
    inLab v (canonOf v u) w = u w := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps v h
  have cell (p : Nat × Bool) (hp : p ∈ stepCellsL v) : u p.1 = p.2 := hu p hp
  have hell : v "ell" + 1 ≤ v "W4" * v "w4" := h.ell_lt
  unfold inLab canonOf
  by_cases h0 : onRail (v "accBase") 0 (v "f" + 1) w
  · obtain ⟨k, hk, rfl⟩ : ∃ k < v "f" + 1, w = v "accBase" + 3 * k := by
      unfold onRail at h0; exact ⟨(w - v "accBase") / 3, by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_rail0 v _ _ _ k hk]
    have e := cell (v "accBase" + 3 * k, (0 : Nat).testBit k) (by
      simp only [stepCellsL, List.mem_append]
      left; left; left; left; left
      exact (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, hk, rfl⟩)
    simpa using e.symm
  by_cases h1 : onRail (v "accBase") 1 (v "f" + 1) w
  · obtain ⟨k, hk, rfl⟩ : ∃ k < v "f" + 1, w = v "accBase" + (3 * k + 1) := by
      unfold onRail at h1; exact ⟨(w - (v "accBase" + 1)) / 3, by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_rail1 v _ _ _ k hk]
    exact testBit_bitWord (fun k ↦ u (v "accBase" + (3 * k + 1))) _ k hk
  by_cases h2 : onRail (v "accBase") 2 (v "f" + 2) w
  · obtain ⟨k, hk, rfl⟩ : ∃ k < v "f" + 2, w = v "accBase" + (3 * k + 2) := by
      unfold onRail at h2; exact ⟨(w - (v "accBase" + 2)) / 3, by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_rail2 v _ _ _ k hk]
    have e := cell (v "accBase" + 2 + 3 * k, (0 : Nat).testBit k) (by
      simp only [stepCellsL, List.mem_append]
      left; left; left; left; right
      exact (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, hk, rfl⟩)
    rw [show v "accBase" + (3 * k + 2) = v "accBase" + 2 + 3 * k by omega]
    simpa using e.symm
  by_cases h3 : onRail (v "resBase") 1 (v "W4" * v "w4") w
  · obtain ⟨k, hk, rfl⟩ : ∃ k < v "W4" * v "w4", w = v "resBase" + 1 + 3 * k := by
      unfold onRail at h3; exact ⟨(w - (v "resBase" + 1)) / 3, by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_res v _ _ _ h k hk]
    by_cases hkl : k < v "ell" + 1
    · exact testBit_bitWord (fun k ↦ u (v "resBase" + 1 + 3 * k)) _ k hkl
    · rw [testBit_bitWord_high _ _ _ (by omega)]
      have e := cell (v "resBase" + 1 + 3 * (v "ell" + 1 + (k - (v "ell" + 1))), false) (by
        simp only [stepCellsL, List.mem_append]
        right
        exact List.mem_map.mpr ⟨k - (v "ell" + 1), List.mem_range.mpr (by omega), rfl⟩)
      rw [show v "ell" + 1 + (k - (v "ell" + 1)) = k by omega] at e
      exact e.symm
  by_cases hA : v "addrBase" ≤ w ∧ w < v "addrBase" + v "w4"
  · obtain ⟨t, ht, rfl⟩ : ∃ t < v "w4", w = v "addrBase" + t :=
      ⟨w - v "addrBase", by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_addr v _ _ _ h t ht]
    exact (cell (v "addrBase" + t, false) (by
      simp only [stepCellsL, List.mem_append]
      left; left; left; right
      exact (mem_zeroBandCells _ _ _).mpr ⟨t, ht, rfl⟩)).symm
  by_cases hP : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ v "w4"
  · obtain ⟨t, ht, rfl⟩ : ∃ t < 2 ^ v "w4", w = v "ppBase" + t :=
      ⟨w - v "ppBase", by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_pp v _ _ _ h t ht]
    exact (cell (v "ppBase" + t, false) (by
      simp only [stepCellsL, List.mem_append]
      left; left; right
      exact (mem_zeroBandCells _ _ _).mpr ⟨t, ht, rfl⟩)).symm
  by_cases hB : v "cb" ≤ w ∧ w < v "cb" + stepSize v
  · rw [HoareLoop4StepCoherent.lab0_rec v _ _ _ h w hB]
    exact (cell (w, false) (by
      simp only [stepCellsL, List.mem_append]
      left; right
      exact (mem_zeroBandCells _ _ _).mpr ⟨w - v "cb", by omega, by
        rw [show v "cb" + (w - v "cb") = w by omega]⟩)).symm
  rw [HoareLoop4StepCoherent.lab0_out v _ _ _ w ⟨h0, h1, h2, h3, hA, hP, hB⟩]
  exact testBit_bitWord u _ w hw

/-- The framed row on the pair of any two labels meeting its cells with an accumulator below the
modulus: each goes to its row member's exit label. -/
theorem framed_on_clean (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) (h : Layout v)
    (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    (rs : List Nat) (hrs : ∀ w ∈ stepBand v, w ∈ rs) (hrsd : ∀ w ∈ rs, w < v "dim")
    (C : BaseCom (v "dim")) (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C)
    (f g : Nat → Bool) (hf : Meets (stepCellsL v) f) (hg : Meets (stepCellsL v) g)
    (haf : accW v f < v "trunc") (hag : accW v g < v "trunc") :
    forgetRest (v "dim") rs (c_eval C (outerOf (v "dim") f g)) =
      forgetRest (v "dim") rs (outerOf (v "dim") (outLab T v (canonOf v f))
        (outLab T v (canonOf v g))) := by
  have ef : f_to_vec (v "dim") f = f_to_vec (v "dim") (inLab v (canonOf v f)) :=
    f_to_vec_congr _ _ _ (fun w hw ↦ (inLab_canon v h f hf w hw).symm)
  have eg : f_to_vec (v "dim") g = f_to_vec (v "dim") (inLab v (canonOf v g)) :=
    f_to_vec_congr _ _ _ (fun w hw ↦ (inLab_canon v h g hg w hw).symm)
  have hm := framed_on_members F c v hv T hT hi hpre _ _ (canon_mem v f haf) (canon_mem v g hag) rs
    hrs hrsd C hB
  simpa only [outerOf, ef, eg] using hm

/-- A basis label meeting the step's input cells meets the framed row's cells, with its row index
the register word, the residue and the accumulator it carries. -/
theorem state_meets_cells (v : String → Nat) (h : Layout v) (a r : Nat)
    (ha : a < v "trunc") (hr : r < 2 ^ (v "ell" + 1)) (f : Nat → Bool)
    (hf : ∀ p ∈ HoareLoop4Window.state v r a 0, f p.1 = p.2) :
    Meets (stepCellsL v) f ∧ canonOf v f = (bitWord f (v "dim"), r, a) := by
  have hell := h.ell_lt
  have htl := h.trunc_le
  have hal : a < 2 ^ (v "f" + 1) := by
    have : 2 ^ (v "f" + 1) = 2 * 2 ^ v "f" := by rw [pow_succ]; omega
    omega
  have mem (p : Nat × Bool) (hp : p ∈ HoareLoop4Window.state v r a 0) : f p.1 = p.2 := hf p hp
  have st (p : Nat × Bool) :
      p ∈ HoareLoop4Window.state v r a 0 ↔
        ((((((p ∈ wordCells (v "addrBase") 1 (v "w4") 0 ∨
          p ∈ wordCells (v "ppBase") 1 (2 ^ v "w4") 0) ∨
          p ∈ wordCells (v "accBase" + 1) 3 (v "f" + 1) a) ∨
          p ∈ wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r) ∨
          p ∈ wordCells (v "accBase") 3 (v "f" + 1) 0) ∨
          p ∈ wordCells (v "accBase" + 2) 3 (v "f" + 2) 0) ∨
          p ∈ zeroBandCells (v "cb") (stepSize v)) := by
    simp only [HoareLoop4Window.state, List.mem_append]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [stepCellsL, List.mem_append,
    FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_map,
      List.mem_range] at hp
    rcases hp with (((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨k, hk, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact mem _ ((st _).mpr (Or.inl (Or.inl (Or.inr
        ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, hk, rfl⟩)))))
    · exact mem _ ((st _).mpr
        (Or.inl (Or.inr ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, hk, rfl⟩))))
    · have e := mem (v "addrBase" + 1 * k, (0 : Nat).testBit k) ((st _).mpr
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
          ⟨k, hk, rfl⟩))))))))
      simpa using e
    · have e := mem (v "ppBase" + 1 * k, (0 : Nat).testBit k) ((st _).mpr
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
          ⟨k, hk, rfl⟩))))))))
      simpa using e
    · exact mem _ ((st _).mpr (Or.inr ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
    · have e := mem (v "resBase" + 1 + 3 * (v "ell" + 1 + t), r.testBit (v "ell" + 1 + t))
        ((st _).mpr (Or.inl (Or.inl (Or.inl (Or.inr
          ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
          ⟨v "ell" + 1 + t, by omega, rfl⟩))))))
      rw [Nat.testBit_eq_false_of_lt (hr.trans_le (Nat.pow_le_pow_right (by decide)
        (by omega)))] at e
      exact e
  · have hacc : accW v f = a := by
      apply (bitWord_eq_iff _ _ _ hal).mpr
      intro k hk
      have e := mem (v "accBase" + 1 + 3 * k, a.testBit k) ((st _).mpr (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inr ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _
        _ _).mpr ⟨k, hk, rfl⟩)))))))
      rw [show v "accBase" + 1 + 3 * k = v "accBase" + (3 * k + 1) by omega] at e
      exact e
    have hres : bitWord (fun k ↦ f (v "resBase" + 1 + 3 * k)) (v "ell" + 1) = r := by
      apply (bitWord_eq_iff _ _ _ hr).mpr
      intro k hk
      exact mem (v "resBase" + 1 + 3 * k, r.testBit k) ((st _).mpr (Or.inl (Or.inl (Or.inl
        (Or.inr ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, by omega, rfl⟩))))))
    unfold canonOf
    rw [hacc, hres]

#verify_clean rowEnc_injective
#verify_clean rowFiber_encode
#verify_clean familyAll_density
#verify_clean prepared_rowFamily
#verify_clean framed_on_family
#verify_clean framed_on_members
#verify_clean inLab_canon
#verify_clean framed_on_clean
#verify_clean state_meets_cells

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
