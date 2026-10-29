import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackBasisLabels

/-!
# Canonical conditional add-back row consumed on caller labels

A parent consumes the canonical conditional add-back row on its own labels. The existing cell premises
determine the canonical label at every physical wire; fiber amplitudes retain arbitrary spectator correlations
and the wrap phase. `row_on_labels` applies the row on the caller's labels and `row_on_label_mixture` applies
it on mixed caller labels with arbitrary spectators.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3AddBackFamily

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddBackPlacement (Layout input)
open HoareModAddBackFamily (label indices mem_indices)
open HoareModAddBackSourceConsume (inputLabel)
open HoareModAddBackChain (wrap result)
open HoareModAddBackSource (row)
open ResourceProof (gDefs)

theorem row_on_labels (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (b : I → Nat)
    (hb : ∀ i ∈ S, b i < 2 ^ (v "bits" + 1))
    (hf : ∀ i ∈ S, ∀ p ∈ input (v "base") (v "bits") (v "cb") (v "rOff") (b i),
      f i p.1 = p.2)
    (rs : List Nat) (hcover : ∀ w, v "cb" ≤ w → w < v "cb" + v "bits" → w ∈ rs)
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) (m : Fin (2 ^ 1)) :
    RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
      (c_eval C (superOf (v "dim") S a f)) ∧
    forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
      (c_eval C (superOf (v "dim") S a f))) =
      forgetRest (v "dim") rs ((1 / 2 : ℂ) • superOf (v "dim") S
        (fun i ↦ a i * (-1 : ℂ) ^ (m.val * wrap (v "bits") (b i)))
        (fun i ↦ label (v "base") (v "bits") (v "cb") (v "rOff")
          (bitWord (f i) (v "dim")) (result (v "bits") (v "p") (b i)) m.val)) := by
  let canon := fun i ↦ (bitWord (f i) (v "dim"), b i)
  have hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits") := by
    intro i hi
    exact (mem_indices _ _ _).mpr ⟨bitWord_lt _ _, hb i hi⟩
  have he : superOf (v "dim") S a (fun i ↦ inputLabel v (canon i)) =
      superOf (v "dim") S a f := by
    apply HoareCascadeConsume.superOf_congr_on
    intro i hi q hq
    exact (HoareModAddBackBasisLabels.input_label (v "dim") (v "base") (v "bits")
      (v "cb") (v "rOff") (b i) (f i) (hf i hi) q hq).symm
  have hh := HoareModAddBackSourceConsume.row_on_superposition F c v hv h hr
    S a canon hcan rs hcover C rows m
  rw [he] at hh
  exact hh

#verify_clean row_on_labels

open Matrix

/-- Apply the same parsed add-back row to mixed caller labels with arbitrary spectators. -/
theorem row_on_label_mixture (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    {I J : Type} (S : Finset I) (T : Finset J) (p : J → ℂ) (a a' : J → I → ℂ)
    (f : I → Nat → Bool) (b : I → Nat)
    (hb : ∀ i ∈ S, b i < 2 ^ (v "bits" + 1))
    (hf : ∀ i ∈ S, ∀ q ∈ input (v "base") (v "bits") (v "cb") (v "rOff") (b i),
      f i q.1 = q.2)
    (rs : List Nat) (hcover : ∀ w, v "cb" ≤ w → w < v "cb" + v "bits" → w ∈ rs)
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) (m : Fin (2 ^ 1)) :
    let ik := fun amp : I → ℂ ↦ ∑ i ∈ S, amp i • f_to_vec (v "dim") (f i)
    let ok := fun amp : I → ℂ ↦ ∑ i ∈ S,
      (amp i * (-1 : ℂ) ^ (m.val * wrap (v "bits") (b i))) •
        f_to_vec (v "dim") (label (v "base") (v "bits") (v "cb") (v "rOff")
          (bitWord (f i) (v "dim")) (result (v "bits") (v "p") (b i)) m.val)
    RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ)))) =
        ∑ j ∈ T, p j • forgetRest (v "dim") rs
          ((1 / 2 : ℂ) • (ok (a j) * (ok (a' j))ᴴ)) := by
  let canon := fun i ↦ (bitWord (f i) (v "dim"), b i)
  have hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits") := by
    intro i hi
    exact (mem_indices _ _ _).mpr ⟨bitWord_lt _ _, hb i hi⟩
  have he (amp : I → ℂ) :
      (∑ i ∈ S, amp i • f_to_vec (v "dim") (inputLabel v (canon i))) =
        ∑ i ∈ S, amp i • f_to_vec (v "dim") (f i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply f_to_vec_congr
    intro q hq
    exact (HoareModAddBackBasisLabels.input_label (v "dim") (v "base") (v "bits")
      (v "cb") (v "rOff") (b i) (f i) (hf i hi) q hq).symm
  have hh := HoareModAddBackSourceConsume.row_on_mixture F c v hv h hr
    S T p a a' canon hcan rs hcover C rows m
  dsimp only at hh ⊢
  simp_rw [he] at hh
  exact hh

#verify_clean row_on_label_mixture

end FormalRV.Audit.Gidney2025.HoareLoop3AddBackFamily
