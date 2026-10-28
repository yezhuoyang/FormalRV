import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Record.RecordMixtureConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddBackSourceCells

/-!
# Canonical add-back row on a coherent parent

This module applies the canonical conditional add-back row to a coherent parent at its fiber amplitude: the
labels `inputLabel` and `outputLabel`, the fiber amplitude `fiberAmp` (`fiber_encode`, `amplitude_fiber`),
the prepared input and output, and the row on a superposition, on pairs and on a mixture
(`row_on_superposition`, `row_on_pairs`, `row_on_mixture`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackSourceConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddBackPlacement (Layout)
open HoareModAddBackFamily (Index indices encode label)
open HoareModAddBackDelta (reading values reading_values encode_injective)
open HoareModAddBackEnvelope (family target amplitude coeff)
open HoareModAddBackSource (row source_fields)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)

def inputLabel (v : String → Nat) (k : Index) : Nat → Bool :=
  label (v "base") (v "bits") (v "cb") (v "rOff") k.1 k.2 0

def outputLabel (v : String → Nat) (m : Nat) (k : Index) : Nat → Bool :=
  label (v "base") (v "bits") (v "cb") (v "rOff") k.1
    (result (v "bits") (v "p") k.2) m

noncomputable def fiberAmp (dim : Nat) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) : Nat → ℂ :=
  fun n ↦ ∑ i ∈ S.filter (fun i ↦ encode dim (canon i) = n), a i

theorem fiber_encode (dim bits : Nat) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices dim bits)
    (k : Index) (hk : k ∈ indices dim bits) :
    fiberAmp dim S a canon (encode dim k) =
      ∑ i ∈ S.filter (fun i ↦ canon i = k), a i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨hi, encode_injective dim bits _ _ (hcan i hi) hk he⟩
  · rintro ⟨hi, he⟩; exact ⟨hi, by rw [he]⟩

theorem amplitude_fiber (c : Ctx) (dim bits m : Nat) {I : Type} (S : Finset I)
    (a : I → ℂ) (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices dim bits)
    (k : Index) (hk : k ∈ indices dim bits) :
    amplitude (reading c (fiberAmp dim S a canon) m) dim k =
      ∑ i ∈ S.filter (fun i ↦ canon i = k), a i := by
  change (reading c (fiberAmp dim S a canon) m).lookupAmp "α" (encode dim k) = _
  simp only [reading, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true, if_true,
    Option.map_some, Option.getD_some]
  exact fiber_encode dim bits S a canon hcan k hk

theorem prepared_input (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits")) (m : Nat) :
    PreparedState gDefs (F + 1) (reading c (fiberAmp (v "dim") S a canon) m) (v "dim")
      { ket := family false } = superOf (v "dim") S a (fun i ↦ inputLabel v (canon i)) := by
  have he := HoareModAddBackEnvelope.family_density false F
    (reading c (fiberAmp (v "dim") S a canon) m) (values v m)
    (reading_values c v _ m hv) h
  change PreparedState gDefs (F + 1) (reading c (fiberAmp (v "dim") S a canon) m)
    (v "dim") { ket := family false } = superOf (v "dim") (indices (v "dim") (v "bits"))
      (coeff false (reading c (fiberAmp (v "dim") S a canon) m) (values v m)) (inputLabel v)
    at he
  rw [he]
  rw [HoareConstAddConsume.superOf_reindex (v "dim") S (indices (v "dim") (v "bits"))
    a _ (inputLabel v) canon hcan (fun _ _ ↦ rfl)]
  apply HoareConstAddConsume.superOf_congr_amp
  intro k hk
  simp only [coeff, Bool.false_eq_true, if_false, mul_one]
  exact amplitude_fiber c _ _ m S a canon hcan k hk

theorem prepared_output (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits")) (m : Nat) :
    PreparedState gDefs (F + 1) (reading c (fiberAmp (v "dim") S a canon) m) (v "dim")
      { ket := target } = (1 / 2 : ℂ) • superOf (v "dim") S
        (fun i ↦ a i * (-1 : ℂ) ^ (m * wrap (v "bits") (canon i).2))
        (fun i ↦ outputLabel v m (canon i)) := by
  have he := HoareModAddBackPrepared.target_density F
    (reading c (fiberAmp (v "dim") S a canon) m) (values v m)
    (reading_values c v _ m hv) h
  change PreparedState gDefs (F + 1) (reading c (fiberAmp (v "dim") S a canon) m)
    (v "dim") { ket := target } = (1 / 2 : ℂ) •
      superOf (v "dim") (indices (v "dim") (v "bits"))
        (coeff true (reading c (fiberAmp (v "dim") S a canon) m) (values v m))
        (outputLabel v m) at he
  rw [he]
  congr 1
  rw [HoareConstAddConsume.superOf_reindex (v "dim") S (indices (v "dim") (v "bits"))
    _ _ (outputLabel v m) canon hcan (fun _ _ ↦ rfl)]
  apply HoareConstAddConsume.superOf_congr_amp
  intro k hk
  change amplitude (reading c (fiberAmp (v "dim") S a canon) m) (v "dim") k *
    (-1 : ℂ) ^ (m * wrap (v "bits") k.2) = _
  rw [amplitude_fiber c _ _ m S a canon hcan k hk, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits"))
    (rs : List Nat) (hcover : ∀ w, v "cb" ≤ w → w < v "cb" + v "bits" → w ∈ rs)
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) (m : Fin (2 ^ 1)) :
    RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
      (c_eval C (superOf (v "dim") S a (fun i ↦ inputLabel v (canon i)))) ∧
    forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
      (c_eval C (superOf (v "dim") S a (fun i ↦ inputLabel v (canon i))))) =
      forgetRest (v "dim") rs ((1 / 2 : ℂ) • superOf (v "dim") S
        (fun i ↦ a i * (-1 : ℂ) ^ (m.val * wrap (v "bits") (canon i).2))
        (fun i ↦ outputLabel v m.val (canon i))) := by
  let cc := reading c (fiberAmp (v "dim") S a canon) m.val
  have hvc := reading_values c v (fiberAmp (v "dim") S a canon) m.val hv
  have rr := HoareModAddBackSourceCells.rows_of_source F c v hv h C rows
    (fiberAmp (v "dim") S a canon) m
  have hin := prepared_input F c v hv h S a canon hcan m.val
  have hout := prepared_output F c v hv h S a canon hcan m.val
  have hp := rr _ (show StateAssertionHolds gDefs (F + 1) cc (v "dim")
      (some { ket := family false }) (superOf (v "dim") S a (fun i ↦ inputLabel v (canon i)))
      from by rw [← hin]; exact ⟨rfl, by simp [cregHolds]⟩)
  have hs := (HoareModAddBackCondition.conditionalPost_iff (F + 1) cc (values v m.val)
    hvc h hr m rfl _ _).mp hp
  refine ⟨hs.2.1, ?_⟩
  let rsRow := restWires (v "dim") (Ket.wires gDefs (F + 1) cc target)
  have he : forgetRest (v "dim") rsRow
      (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
        (c_eval C (superOf (v "dim") S a (fun i ↦ inputLabel v (canon i))))) =
      forgetRest (v "dim") rsRow
        (PreparedState gDefs (F + 1) cc (v "dim") { ket := target }) := hs.2.2.1
  rw [hout] at he
  have hsub : ∀ w ∈ rsRow, w ∈ rs := by
    intro w hw
    obtain ⟨hlo, hhi⟩ :=
      (HoareModAddBackFootprint.output_rest (F + 1) cc (values v m.val) hvc h w).mp hw
    exact hcover w hlo hhi
  have hfit : ∀ w ∈ rsRow, w < v "dim" := restWires_lt _ _
  rw [← forgetRest_absorb_subset (v "dim") rsRow rs hsub hfit, he,
    forgetRest_absorb_subset (v "dim") rsRow rs hsub hfit]

#verify_clean fiber_encode
#verify_clean prepared_input
#verify_clean prepared_output
#verify_clean row_on_superposition

open Matrix
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (forgetRest_add forgetRest_smul)

/-- The parsed conditional row determines both indices of every coherent cross term. -/
theorem row_on_pairs (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    {I : Type} (S : Finset I) (a a' : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits"))
    (rs : List Nat) (hcover : ∀ w, v "cb" ≤ w → w < v "cb" + v "bits" → w ∈ rs)
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) (m : Fin (2 ^ 1)) :
    let input := fun b : I → ℂ ↦ ∑ i ∈ S, b i • f_to_vec (v "dim") (inputLabel v (canon i))
    let output := fun b : I → ℂ ↦ ∑ i ∈ S,
      (b i * (-1 : ℂ) ^ (m.val * wrap (v "bits") (canon i).2)) •
        f_to_vec (v "dim") (outputLabel v m.val (canon i))
    RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
        (c_eval C (input a * (input a')ᴴ)) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
        (c_eval C (input a * (input a')ᴴ))) =
        forgetRest (v "dim") rs ((1 / 2 : ℂ) • (output a * (output a')ᴴ)) := by
  let ik : (I → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ i ∈ S, (LinearMap.proj i).smulRight (f_to_vec (v "dim") (inputLabel v (canon i)))
  let ok : (I → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ i ∈ S, (LinearMap.proj i).smulRight
      (((-1 : ℂ) ^ (m.val * wrap (v "bits") (canon i).2)) •
        f_to_vec (v "dim") (outputLabel v m.val (canon i)))
  have pure (b : I → ℂ) := row_on_superposition F c v hv h hr S b canon hcan
    rs hcover C rows m
  let evalMap : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := c_eval C
      map_add' := c_eval_add C
      map_smul' := fun k x ↦ c_eval_smul C k x }
  let sumMap : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := fun rho ↦ ∑ r : Fin (2 ^ 1),
        RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 r (c_eval C rho)
      map_add' := fun x y ↦ by
        simp only [c_eval_add, RecordPartition.branch, Matrix.mul_add, Matrix.add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun k x ↦ by
        simp only [c_eval_smul, RecordPartition.branch_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hc := linear_pair_of_pure_family evalMap sumMap ik ik (fun b ↦ by
    simpa only [evalMap, sumMap, ik, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      superOf_eq_ket, RecordPartition.ClassicalOn] using (pure b).1) a a'
  let selectedMap : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := fun rho ↦ forgetRest (v "dim") rs
        (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m (c_eval C rho))
      map_add' := fun x y ↦ by
        simp only [c_eval_add, RecordPartition.branch, Matrix.mul_add, Matrix.add_mul,
          forgetRest_add]
      map_smul' := fun k x ↦ by
        simp only [c_eval_smul, RecordPartition.branch_smul, forgetRest_smul,
          RingHom.id_apply] }
  let targetMap : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := fun rho ↦ forgetRest (v "dim") rs ((1 / 2 : ℂ) • rho)
      map_add' := fun x y ↦ by simp only [smul_add, forgetRest_add]
      map_smul' := fun k x ↦ by
        simp only [forgetRest_smul, RingHom.id_apply, smul_smul, mul_comm] }
  have hs := linear_pair_of_pure_family selectedMap targetMap ik ok (fun b ↦ by
    simpa only [selectedMap, targetMap, ik, ok, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      superOf_eq_ket, smul_smul] using (pure b).2) a a'
  constructor
  · simpa only [RecordPartition.ClassicalOn, evalMap, sumMap, ik, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply] using hc
  · simpa only [selectedMap, targetMap, ik, ok, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      smul_smul] using hs

#verify_clean row_on_pairs

/-- Finite mixed inputs retain both amplitude indices and the authored branch weight. -/
theorem row_on_mixture (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    {I J : Type} (S : Finset I) (T : Finset J) (p : J → ℂ) (a a' : J → I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices (v "dim") (v "bits"))
    (rs : List Nat) (hcover : ∀ w, v "cb" ≤ w → w < v "cb" + v "bits" → w ∈ rs)
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) (m : Fin (2 ^ 1)) :
    let input := fun b : I → ℂ ↦ ∑ i ∈ S, b i • f_to_vec (v "dim") (inputLabel v (canon i))
    let output := fun b : I → ℂ ↦ ∑ i ∈ S,
      (b i * (-1 : ℂ) ^ (m.val * wrap (v "bits") (canon i).2)) •
        f_to_vec (v "dim") (outputLabel v m.val (canon i))
    RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
        (c_eval C (∑ j ∈ T, p j • (input (a j) * (input (a' j))ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
        (c_eval C (∑ j ∈ T, p j • (input (a j) * (input (a' j))ᴴ)))) =
        ∑ j ∈ T, p j • forgetRest (v "dim") rs
          ((1 / 2 : ℂ) • (output (a j) * (output (a' j))ᴴ)) := by
  dsimp only
  apply RecordMixtureConsume.row_on_sum (v "dim") (v "cb" + v "rOff") 1 C T p _ rs m _
    (fun j rho ↦ rho =
      (∑ i ∈ S, a j i • f_to_vec (v "dim") (inputLabel v (canon i))) *
        (∑ i ∈ S, a' j i • f_to_vec (v "dim") (inputLabel v (canon i)))ᴴ)
    (fun _ _ ↦ rfl)
  intro j hj rho hin
  subst rho
  exact row_on_pairs F c v hv h hr S (a j) (a' j) canon hcan rs hcover C rows m

#verify_clean row_on_mixture

end FormalRV.Audit.Gidney2025.HoareModAddBackSourceConsume
