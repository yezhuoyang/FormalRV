import FormalRV.QParamSpec.Hoare.Record.RecordOrderSelection
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareInitialState

/-!
# Preparation loops through the common Hoare rules

These adapters use the existing H-band and Rz commands and matrix products. Each cell consumes
the existing `c_eval_embedU` equation; `Triple.range` composes the loop. No command or matrix
semantics is introduced here. The gradient preparation composes these two loops with `seq`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoarePrepLoops

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPhaseBand
open FormalRV.QParam.Ex1W
open Matrix

/-- The H-loop carries the exact intermediate density matrix as its invariant. -/
theorem hband (dim : Nat) (wire : Nat → Nat) (n : Nat) (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (hBandComW dim wire n)
      (fun σ ↦ σ = bandMatW dim wire n * ρ * (bandMatW dim wire n)ᴴ) := by
  have h := Triple.range
    (fun k ↦ Com.embedU (BaseUCom.H (wire k) : BaseUCom dim))
    (fun k σ ↦ σ = bandMatW dim wire k * ρ * (bandMatW dim wire k)ᴴ) n
    (fun k _ ↦ Triple.exactState (by
      rw [c_eval_embedU, uc_eval_H_eq]
      change _ = (pad_u dim (wire k) hMatrix * bandMatW dim wire k) * ρ *
        (pad_u dim (wire k) hMatrix * bandMatW dim wire k)ᴴ
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]))
  rw [← hBandComW_eq_foldl] at h
  simpa only [bandMatW, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using! h

/-- The rotation loop preserves every intermediate phase through the existing matrix product. -/
theorem rotations (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (n : Nat)
    (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (rzCom dim wire θ n)
      (fun σ ↦ σ = rzMat dim wire θ n * ρ * (rzMat dim wire θ n)ᴴ) := by
  have h := Triple.range
    (fun k ↦ Com.embedU (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim))
    (fun k σ ↦ σ = rzMat dim wire θ k * ρ * (rzMat dim wire θ k)ᴴ) n
    (fun k _ ↦ Triple.exactState (by
      rw [c_eval_embedU, rzMat_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]))
  rw [← rzCom_eq_foldl] at h
  simpa only [rzMat_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using! h

/-- The two preparation loops meet at the same intermediate state. -/
theorem hband_rotations (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (n : Nat)
    (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (Com.useq (hBandComW dim wire n) (rzCom dim wire θ n))
      (fun σ ↦ σ = (rzMat dim wire θ n * bandMatW dim wire n) * ρ *
        (rzMat dim wire θ n * bandMatW dim wire n)ᴴ) := by
  have h := Triple.seq (hband dim wire n ρ)
    (rotations dim wire θ n (bandMatW dim wire n * ρ * (bandMatW dim wire n)ᴴ))
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using! h

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-- Unit trace turns local zero support into the exact retained zero state. -/
theorem normalized_zero_marginal (dim : Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (hz : ∀ p ∈ L, p.2 = false)
    (ρ : DensityMat dim) (htrace : Matrix.trace ρ = 1) (hρ : satCells dim L ρ) :
    forgetRest dim (restWires dim (L.map Prod.fst)) ρ = pureOf dim (fun _ ↦ false) := by
  let rs := restWires dim (L.map Prod.fst)
  let zeros := (List.range dim).map (fun q ↦ (q, false))
  have hzeros : ∀ p ∈ zeros, p.1 < dim := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mp hq
  have hsupport : satCells dim zeros (forgetRest dim rs ρ) := by
    apply triple_of_basis_support (resetChain dim rs) L zeros hL ?_ ρ hρ
    intro f hf
    change satCells dim zeros (forgetRest dim rs (pureOf dim f))
    rw [forgetRest_pure dim rs (restWires_lt _ _) f]
    apply satCells_pure_of_meets dim zeros hzeros
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' : q < dim := List.mem_range.mp hq
    by_cases hqL : q ∈ L.map Prod.fst
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hqL
      have hqf : f q = false := by rw [← he, hf p hp, hz p hp]
      simp only [clearOn, hqf, ite_self]
    · have hqr : q ∈ rs :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hq', by
          simpa only [decide_eq_true_eq] using! hqL⟩
      simp only [clearOn, hqr, ↓reduceIte]
  have ht : Matrix.trace (forgetRest dim rs ρ) = 1 :=
    (trace_forgetRest dim rs (restWires_lt _ _) ρ).trans htrace
  unfold satCells at hsupport
  rw [show cellsProj dim zeros = bandProj dim (List.range dim) (fun _ ↦ false) from
    (RecordOrderSelection.band_cells_physical dim (List.range dim) (fun _ ↦ false)
      (fun _ ↦ false) (fun _ _ ↦ rfl)).symm] at hsupport
  exact FormalRV.Audit.GidneyEkera2021.HoareInitialState.normalized_zero_support dim _ ht hsupport




/-- Lift an existing preparation proof through its unchanged spectator marginal. -/
theorem prepared_zero_semantic (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (b : SpecBlock) (C : BaseCom dim) (band : Band) (post : Assertion)
    (hpre : b.assumes = some { ket := .w (.ketConst false band) })
    (hpost : b.ensures = some post) (hpk : Assertion.asWriter post = none)
    (herr : post.err = none) (hcreg : post.creg = []) (hout : b.outcomes = .none)
    (hfit : ∀ q ∈ band.wires de F c, q < dim)
    (hsub : ∀ q ∈ post.ket.wires de F c, q ∈ band.wires de F c)
    (havoid : ∀ q ∈ restWires dim (band.wires de F c), ComAvoids q C)
    (hwell : ComOK C) (hrow : PreparedAt b de F c dim C) :
    SemanticAt b de F c dim C := by
  let before := restWires dim (band.wires de F c)
  let after := restWires dim (post.ket.wires de F c)
  let zeros := (band.wires de F c).map (fun q ↦ (q, false))
  have hzfit : ∀ p ∈ zeros, p.1 < dim := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hfit q hq
  have hzbits : ∀ p ∈ zeros, p.2 = false := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rfl
  have hba : ∀ q ∈ before, q ∈ after := by
    intro q hq
    simp only [before, after, restWires, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hq ⊢
    exact ⟨hq.1, fun hp ↦ hq.2 (hsub q hp)⟩
  have hzero : PreparedState de F c dim { ket := .w (.ketConst false band) } =
      pureOf dim (fun _ ↦ false) := by
    unfold PreparedState Assertion.toVec
    rw [toVec_ketConst_false]
    rfl
  have hr := hrow _ ⟨_, hpre, hzero.symm⟩
  have hframe (ρ : DensityMat dim) : forgetRest dim after (c_eval C ρ) =
      forgetRest dim after (c_eval C (forgetRest dim before ρ)) := by
    rw [c_eval_forgetRest_comm before havoid,
      forgetRest_absorb_subset dim before after hba (restWires_lt _ _)]
  have row := Triple.of_marginal_row C before after (pureOf dim (fun _ ↦ false))
    (PreparedState de F c dim post) hframe
    (by simpa only [postHolds, hpre, hpost, hpk] using! hr)
  apply semanticAt_of_comOK hwell ⟨_, hpre, rfl⟩ ⟨post, hpost, herr⟩
  intro ρ hp
  have hs : satCells dim zeros ρ := by
    have hs := hp.2.1
    change cellsProj dim zeros * ρ * (cellsProj dim zeros)ᴴ = ρ
    rw [← RecordOrderSelection.band_cells_physical dim (band.wires de F c)
      (fun _ ↦ false) (fun _ ↦ false) (fun _ _ ↦ rfl)]
    change bandProj dim (band.wires de F c) (fun _ ↦ false) * ρ *
      (bandProj dim (band.wires de F c) (fun _ ↦ false))ᴴ = ρ
    simpa only [StateAssertionHolds, AssertionHolds, postHolds, hpre,
      Assertion.asWriter, satisfiesWriter, Writer.proj] using! hs
  have hm := normalized_zero_marginal dim zeros hzfit hzbits ρ hp.1.2 hs
  have hinput : forgetRest dim before ρ = forgetRest dim before
      (pureOf dim (fun _ ↦ false)) := by
    rw [forgetRest_pure dim before (restWires_lt _ _)]
    have hc : clearOn before (fun _ ↦ false) = (fun _ ↦ false) := by
      funext q
      simp only [clearOn, ite_self]
    rw [hc]
    simpa [zeros, before, List.map_map, Function.comp_def] using! hm
  have result := row ρ hinput
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [AssertionHolds, postHolds, hpost, hpk] using! result
  · simp only [hpost, hcreg, cregHolds, List.not_mem_nil, false_implies, forall_const]
  · simp only [specOutcomes, hout, outcomesHolds]


#verify_clean normalized_zero_marginal
#verify_clean prepared_zero_semantic

end FormalRV.Audit.Gidney2025.HoarePrepLoops
