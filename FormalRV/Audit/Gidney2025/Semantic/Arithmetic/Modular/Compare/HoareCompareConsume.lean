import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Placed comparison row on a finite caller family

This module consumes the placed comparison row on a finite caller family. Fiber amplitudes preserve repeated
labels (`fiberAmp`, `fiberAmp_encode`, `coeff_fiber`), and the output carries the comparison `phase` before
taking its density (`prepared_family`, `row_on_family`, `row_on_superposition`). Only the retained marginal
is promised; no distribution on the discarded comparison records is assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareCompareConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareCompareCoherent
open HoareCompareSweep (comparisonPhase)
open HoareConstAddConsume (superOf_reindex)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs gCmpReq)

noncomputable def fiberAmp (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode dim (canon i) = m), α i

theorem fiberAmp_encode (dim n : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices dim n) (p : Index)
    (hp : p ∈ indices dim n) :
    fiberAmp dim S α canon (encode dim p) =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective dim n _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

noncomputable def phase (n : Nat) (phased : Bool) (p : Index) : ℂ :=
  if phased then comparisonPhase n (p.2 % 2 ^ n) (p.2 >>> n) else 1

theorem coeff_fiber (c : Ctx) (dim n : Nat) (phased : Bool)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim n) (p : Index)
    (hp : p ∈ indices dim n) :
    coeff (ampCtx c (fiberAmp dim S α canon)) dim n phased p =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i * phase n phased (canon i) := by
  change fiberAmp dim S α canon (encode dim p) * phase n phased p = _
  rw [fiberAmp_encode dim n S α canon hcan p hp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem member_value (phased : Bool) (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    (p : Index) (hp : p ∈ indices dim n) :
    basisOf gDefs F (contextI c p) (if phased then output else input) (fun _ ↦ false) =
      lab off n cb p.1 p.2 := by
  have hv' := contextI_values c dim off n cb hv p
  have hz := (mem_indices dim n p).mp hp
  cases phased with
  | false =>
      exact input_basis F _ dim off n cb hv' h _ _
        (contextI_z c p) (contextI_x c p) hz.1
  | true =>
      exact output_basis F _ dim off n cb hv' h _ _
        (contextI_z c p) (contextI_x c p) hz.1

theorem prepared_family (phased : Bool) (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim n) :
    PreparedState gDefs (F + 1) (ampCtx c (fiberAmp dim S α canon)) dim
        { ket := family phased } =
      superOf dim S (fun i ↦ α i * phase n phased (canon i))
        (fun i ↦ lab off n cb (canon i).1 (canon i).2) := by
  let cc := ampCtx c (fiberAmp dim S α canon)
  have hv' : Values cc dim off n cb := values_amps c dim off n cb hv _
  rw [family_density F cc dim off n cb hv' phased]
  rw [superOf_reindex dim S (indices dim n) (fun i ↦ α i * phase n phased (canon i)) _
    (fun p ↦ basisOf gDefs (F + 1) (contextI cc p)
      (if phased then output else input) (fun _ ↦ false)) canon hcan
    (fun i hi ↦ member_value phased (F + 1) cc dim off n cb hv' h _ (hcan i hi))]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp dim _ _ _ _
    (fun p hp ↦ coeff_fiber c dim n phased S α canon hcan p hp)

theorem row_on_family (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim n)
    (rs : List Nat) (hrs : ∀ q, cb ≤ q → q < cb + n → q ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S α
      (fun i ↦ lab off n cb (canon i).1 (canon i).2))) =
      forgetRest dim rs (superOf dim S (fun i ↦ α i * phase n true (canon i))
        (fun i ↦ lab off n cb (canon i).1 (canon i).2)) := by
  let cc := ampCtx c (fiberAmp dim S α canon)
  have hv' : Values cc dim off n cb := values_amps c dim off n cb hv _
  have hrow : BlockAt gCmpReq gDefs (F + 1) cc dim C := by
    rw [binders_shape] at callee
    exact callee (fiberAmp dim S α canon)
      (requires_of_layout (F + 1) cc dim off n cb hv' h)
  have hin := prepared_family false F c dim off n cb hv h S α canon hcan
  simp only [phase, Bool.false_eq_true, ite_false, mul_one] at hin
  have hout := prepared_family true F c dim off n cb hv h S α canon hcan
  have hA : AssertionHolds gDefs (F + 1) cc dim gCmpReq.assumes
      (superOf dim S α (fun i ↦ lab off n cb (canon i).1 (canon i).2)) := by
    rw [source_fields.1]
    change satisfiesKetStab _ _ _ _ _ _
    exact satisfiesKetStab_of_eq _ _ _ _ _ _ hin.symm
  have hE := hrow _ hA
  rw [source_fields.2] at hE
  change satisfiesKetStab _ _ _ _ _ _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest dim _ _ = forgetRest dim _
    (PreparedState gDefs (F + 1) cc dim { ket := family true }) at hE
  change PreparedState _ _ cc _ { ket := family true } = _ at hout
  rw [hout] at hE
  let rowRest := restWires dim (Ket.wires gDefs (F + 1) cc (family true))
  have hsub : ∀ q ∈ rowRest, q ∈ rs := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := rest_is_record (F + 1) cc dim off n cb hv' h q hq
    exact hrs q hlo hhi
  have hfit : ∀ q ∈ rowRest, q < dim := restWires_lt _ _
  rw [← forgetRest_absorb_subset dim rowRest rs hsub hfit, hE,
    forgetRest_absorb_subset dim rowRest rs hsub hfit]

theorem row_on_superposition (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim n) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, ∀ q < dim, Fl i q = lab off n cb (canon i).1 (canon i).2 q)
    (rs : List Nat) (hrs : ∀ q, cb ≤ q → q < cb + n → q ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S α Fl)) =
      forgetRest dim rs (superOf dim S (fun i ↦ α i * phase n true (canon i)) Fl) := by
  have hin := superOf_congr_on dim S α Fl
    (fun i ↦ lab off n cb (canon i).1 (canon i).2) hF
  have hout := superOf_congr_on dim S (fun i ↦ α i * phase n true (canon i)) Fl
    (fun i ↦ lab off n cb (canon i).1 (canon i).2) hF
  rw [hin, hout]
  exact row_on_family F c dim off n cb hv h S α canon hcan rs hrs C callee

#verify_clean fiberAmp_encode
#verify_clean coeff_fiber
#verify_clean member_value
#verify_clean prepared_family
#verify_clean row_on_family
#verify_clean row_on_superposition

end FormalRV.Audit.Gidney2025.HoareCompareConsume
