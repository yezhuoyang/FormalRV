import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4StepContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedConsume

/-!
# Fourth-step coherent source row at one basis amplitude

This module consumes the fourth-step coherent source row at one basis amplitude. `delta` and `deltaCtx` are
the single-member amplitude and its context (`delta_amplitude`, `family_delta`), and `cells_of_block` gives
the caller the fixed-cell consequence from its supplied parsed row alone.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4Specialize

open HoareDlogTables (Tables)

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open ResourceProof (gDefs gL4StepReq)
open HoareLoop4Family
open HoareLoop4Window (family)
open HoareLoop4StepCells (Layout fuel guard_of_requires)
open HoareLoop4StepCells (framed_on_family framed_on_clean mem_rowIdx mem_stepBand
  stepBand layout state_meets_cells accW)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4StepContract (contribution)
open HoareLoop1Contract (ampCtx ampCtx_values)

def delta (v : String → Nat) (p : Index) : Nat → ℂ :=
  fun n ↦ if n = encode v p then 1 else 0

def deltaCtx (c : Ctx) (v : String → Nat) (p : Index) : Ctx := ampCtx c v (delta v p)

theorem encode_injective (v : String → Nat) (p q : Index) (hp : p ∈ indices v)
    (hq : q ∈ indices v) (he : encode v p = encode v q) : p = q := by
  obtain ⟨hp1, hp2, hp3⟩ := (mem_indices v p).mp hp
  obtain ⟨hq1, hq2, hq3⟩ := (mem_indices v q).mp hq
  unfold encode at he
  have h1 : p.1 = q.1 := by
    have hm := congrArg (· % 2 ^ v "cb") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using! hm
  have h2 : p.2.1 + 2 ^ (v "ell" + 1) * p.2.2 =
      q.2.1 + 2 ^ (v "ell" + 1) * q.2.2 := by
    rw [h1] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  have h3 : p.2.1 = q.2.1 := by
    have hm := congrArg (· % 2 ^ (v "ell" + 1)) h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using! hm
  have h4 : p.2.2 = q.2.2 := by
    rw [h3] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h2)
  exact Prod.ext h1 (Prod.ext h3 h4)

theorem delta_amplitude (c : Ctx) (v : String → Nat) (p q : Index)
    (hp : p ∈ indices v) (hq : q ∈ indices v) :
    amplitude (deltaCtx c v p) v q = if q = p then 1 else 0 := by
  have hh : amplitude (deltaCtx c v p) v q = delta v p (encode v q) := by
    simp [amplitude, deltaCtx, ampCtx, Ctx.lookupAmp]
  rw [hh, delta]
  by_cases he : q = p
  · rw [ite_eq_left (by rw [he]), ite_eq_left he]
  · rw [ite_eq_right (fun h ↦ he (encode_injective v q p hq hp h)), ite_eq_right he]

theorem family_delta (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true)
    (p : Index) (hp : p ∈ indices v) :
    Ket.toVec gDefs F (deltaCtx c v p) (v "dim") (family w) =
      f_to_vec (v "dim") (basisOf gDefs F (context (deltaCtx c v p) p) w (fun _ ↦ false)) := by
  rw [family_vector F (deltaCtx c v p) v (ampCtx_values c v hv _) w hw,
    Finset.sum_eq_single p]
  · rw [delta_amplitude c v p p hp hp, ite_eq_left rfl, one_smul]
  · intro q hq hne
    rw [delta_amplitude c v p q hp hq, ite_eq_right hne, zero_smul]
  · intro hn; exact absurd hp hn

theorem lab0_of_cells (v : String → Nat) (h : Layout v) (a r : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ HoareLoop4Window.state v r a 0, f p.1 = p.2) : lab0 v f a r = f := by
  funext q
  by_cases hq : q ∈ (HoareLoop4Window.state v r a 0).map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (lab0_meets_state v h f a r p hp).trans (hf p hp).symm
  · exact HoareLoop4StepCoherent.lab0_out v f a r q (outside_of_not_state v a r q hq)

theorem input_agrees (v : String → Nat) (h : Layout v) (a r : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ HoareLoop4Window.state v r a 0, f p.1 = p.2) (q : Nat)
    (hq : q < v "cb" + HoareLoop4Admission.stepSize v) :
    f q = lab0 v (fun k ↦ (bitWord f (v "cb")).testBit k) a r q := by
  conv_lhs => rw [← lab0_of_cells v h a r f hf]
  unfold lab0
  split_ifs <;> first | rfl | exact (testBit_bitWord f (v "cb") q (by omega)).symm

/-- The caller gets the fixed-cell consequence from its supplied parsed row alone. -/
theorem cells_of_block (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    (a r : Nat) (ha : a < v "trunc") (hr : r < 2 ^ (v "ell" + 1))
    (C : BaseCom (v "dim")) (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C) :
    CellStep (v "dim") C (HoareLoop4Window.state v r a 0)
      (outputCells v ((a + contribution T v r) % v "trunc") r) := by
  have hr0 : SProp'.holds gDefs (fuel F v) (ampCtx c v 0) ResourceProof.gL4StepReq.requires := by
    exact hpre 0
  have h := layout v (guard_of_requires F _ v (ampCtx_values c v hv 0) hr0)
  have hbd := h.band_dim
  have hfit : ∀ p ∈ HoareLoop4Family.outputCells v ((a + contribution T v r) % v "trunc") r,
      p.1 < v "dim" := fun p hp ↦ by
    have := HoareLoop4Family.output_cells_below v h _ _ p hp; omega
  have hnamed : ∀ p ∈ HoareLoop4Family.outputCells v ((a + contribution T v r) % v "trunc") r,
      ∀ q ∈ stepBand v, p.1 ≠ q := fun p hp q hq he ↦ by
    have := HoareLoop4Family.output_cells_below v h _ _ p hp
    have := (mem_stepBand v q).mp hq
    omega
  apply triple_of_basis_support _ _ _ (HoareLoop4Window.state_fit v h.guard r a 0)
  intro f hf
  obtain ⟨hm, hc⟩ := state_meets_cells v h a r ha hr f hf
  have hacc : accW v f = a := by
    have := congrArg (fun p ↦ p.2.2) hc
    exact this
  have hE := framed_on_clean F c v hv T hT h hi hpre (stepBand v) (fun w hw ↦ hw)
    (fun w hw ↦ by have := (mem_stepBand v w).mp hw; omega) C hB f f hm hm
    (by rw [hacc]; exact ha) (by rw [hacc]; exact ha)
  have hpsd := c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose
    (f_to_vec (v "dim") f))
  refine satCells_of_forgetRest _ _ hfit
    (fun q hq ↦ by have := (mem_stepBand v q).mp hq; omega) hnamed _ hpsd ?_
  rw [hE]
  apply satCells_forgetRest _ _ hnamed
  apply satCells_outerOf _ hfit _ _
  all_goals
    intro p hp
    rw [hc]
    exact HoareLoop4Family.lab0_meets_state v h _ _ _ p
      ((HoareLoop4Family.state_output_split v _ _ p).mpr (Or.inl hp))

#verify_clean encode_injective
#verify_clean family_delta
#verify_clean lab0_of_cells
#verify_clean input_agrees
#verify_clean cells_of_block

end FormalRV.Audit.Gidney2025.HoareLoop4Specialize
