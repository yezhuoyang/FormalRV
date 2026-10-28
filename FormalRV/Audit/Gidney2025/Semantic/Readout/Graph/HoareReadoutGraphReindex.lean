import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphChannel

/-!
# Matching a caller's coherent family with the readout row

This module matches a caller's finite coherent family with the parsed readout row by summing fiber
amplitudes (`fiber`, `regroup`): `row_on_superposition` reads the row on a caller's superposition whose
labels map into the row's indices.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphReindex

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Audit.Gidney2025.HoareReadoutContracts (Geometry)
open ReadoutGraphValues (defs word)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphDensity (indices)
open ReadoutGraphFamily (input output sign)
open ReadoutGraphChannel (inputState outputState)

noncomputable def fiber {ι : Type} (S : Finset ι) (a : ι → ℂ) (label : ι → Nat)
    (z : Nat) : ℂ := ∑ i ∈ S.filter (fun i ↦ label i = z), a i

theorem regroup {ι : Type} (dim : Nat) (S : Finset ι) (T : Finset Nat) (a : ι → ℂ)
    (f : ι → Nat → Bool) (g : Nat → Nat → Bool) (label : ι → Nat)
    (hmap : ∀ i ∈ S, label i ∈ T)
    (hlab : ∀ i ∈ S, f_to_vec dim (f i) = f_to_vec dim (g (label i))) :
    superOf dim S a f = superOf dim T (fiber S a label) g := by
  have hv : ∑ i ∈ S, a i • f_to_vec dim (f i) =
      ∑ z ∈ T, fiber S a label z • f_to_vec dim (g z) := by
    simp only [fiber, Finset.sum_smul]
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i ↦ a i • f_to_vec dim (f i))]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [hlab i hi.1, hi.2]
  rw [superOf_eq_ket, superOf_eq_ket, hv]

theorem input_state (v : String → Nat) {ι : Type} (S : Finset ι) (a : ι → ℂ)
    (label : ι → Nat) (b : Nat → ℂ) (f : ι → Nat → Bool)
    (hmap : ∀ i ∈ S, label i ∈ indices v)
    (hlab : ∀ i ∈ S, f_to_vec (v "dim") (f i) = f_to_vec (v "dim")
      (input (v "base") (v "stride") (v "W") (word (v "W") (b (label i))) (label i))) :
    inputState v (fiber S a label) b = superOf (v "dim") S a f :=
  (regroup _ _ _ _ _ _ _ hmap hlab).symm

theorem output_state (v : String → Nat) {ι : Type} (S : Finset ι) (a : ι → ℂ)
    (label : ι → Nat) (b : Nat → ℂ) (hmap : ∀ i ∈ S, label i ∈ indices v)
    (m : Fin (2 ^ v "W")) :
    outputState v (fiber S a label) b m = (1 / 2 : ℂ) ^ v "W" •
      superOf (v "dim") S
        (fun i ↦ a i * sign (v "W") m.val (word (v "W") (b (label i))))
        (fun i ↦ output (v "cb") (v "W") m.val (label i)) := by
  rw [regroup (v "dim") S (indices v) _ _ (output (v "cb") (v "W") m.val)
    label hmap (fun _ _ ↦ rfl)]
  unfold outputState
  congr 2
  funext z
  simp only [fiber, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (label : ι → Nat) (b : Nat → ℂ)
    (f : ι → Nat → Bool) (hmap : ∀ i ∈ S, label i ∈ indices v)
    (hlab : ∀ i ∈ S, f_to_vec (v "dim") (f i) = f_to_vec (v "dim")
      (input (v "base") (v "stride") (v "W") (word (v "W") (b (label i))) (label i))) :
    c_eval C (superOf (v "dim") S a f) = ∑ m : Fin (2 ^ v "W"),
      (1 / 2 : ℂ) ^ v "W" • superOf (v "dim") S
        (fun i ↦ a i * sign (v "W") m.val (word (v "W") (b (label i))))
        (fun i ↦ output (v "cb") (v "W") m.val (label i)) := by
  rw [← input_state v S a label b f hmap hlab]
  rw [ReadoutGraphChannel.family F c v hc hr hg ht C rows]
  apply Finset.sum_congr rfl
  intro m _
  exact output_state v S a label b hmap m

#verify_clean regroup
#verify_clean input_state
#verify_clean output_state
#verify_clean row_on_superposition

end ReadoutGraphReindex

end FormalRV.Audit.Gidney2025
