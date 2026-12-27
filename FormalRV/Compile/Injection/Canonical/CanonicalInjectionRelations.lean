import FormalRV.Compile.Injection.Canonical.CanonicalInjectionAxes
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionReset
import FormalRV.QParamPPM.Pauli.PauliMeasurementChannel
import FormalRV.QParamPPM.Pauli.PauliProductResources
import FormalRV.QParamPPM.Quarter.GenericQuarterBranch

/-!
# Injection algebra laws for the canonical source axes

This module derives the injection algebra laws from bounded distinct source axes and a fresh helper; these
hypotheses concern wire names, and none is a supplied quantum operator equation. `circuit_bounded`,
`circuit_distinct` and `circuit_fresh` transfer the wire conditions to `circuitWords`; `square`, `hermitian`
and `commutes` prove that the source product is an involution, is Hermitian and commutes at the helper wire,
and `joint` collects these laws.
-/

namespace FormalRV.Compile.CanonicalInjectionRelations

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PPM.Prog
open CanonicalSourceExecution CanonicalInjectionAxes
open PauliBasisConjugation PauliMeasurementChannel PauliProductResources
open GenericQuarterChannel

variable (width : Nat) (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)

include bounds

theorem circuit_bounded : ∀ f ∈ circuitWords width words, f.qubit < width := by
  intro f hf
  simp only [circuitWords, List.mem_reverse, List.mem_map] at hf
  obtain ⟨w, hw, rfl⟩ := hf
  have h := bounds w hw
  dsimp only
  omega

theorem circuit_distinct (distinct : (words.map Prod.snd).Nodup) :
    ((circuitWords width words).map PFactor.qubit).Nodup := by
  have hd := List.Nodup.map_on (f := fun i ↦ width - i - 1) (by
    intro i hi j hj he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    have hwi := bounds w hw
    have hvj := bounds v hv
    dsimp only at he
    omega) distinct
  simpa only [circuitWords, List.map_reverse, List.nodup_reverse, List.map_map,
    Function.comp_def] using! hd

theorem circuit_fresh (helper : Fin width) (fresh : ∀ w ∈ words, w.2 ≠ helper.val) :
    width - helper.val - 1 ∉ (circuitWords width words).map PFactor.qubit := by
  intro hm
  obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
  simp only [circuitWords, List.mem_reverse, List.mem_map] at hf
  obtain ⟨w, hw, rfl⟩ := hf
  have hb := bounds w hw
  have hn := fresh w hw
  have hh := helper.isLt
  dsimp only at he
  omega

theorem square (distinct : (words.map Prod.snd).Nodup) :
    CanonicalSourceExecution.product width words *
      CanonicalSourceExecution.product width words = 1 := by
  rw [CanonicalInjectionAxes.product width words bounds]
  exact paulis_squared width _ (circuit_distinct width words bounds distinct)
    (circuit_bounded width words bounds)

theorem hermitian (distinct : (words.map Prod.snd).Nodup) :
    (CanonicalSourceExecution.product width words).conjTranspose =
      CanonicalSourceExecution.product width words := by
  rw [CanonicalInjectionAxes.product width words bounds]
  exact paulis_adjoint width _ (circuit_distinct width words bounds distinct)

theorem commutes (helper : Fin width) (fresh : ∀ w ∈ words, w.2 ≠ helper.val) :
    CommutesAt (CanonicalSourceExecution.product width words) (width - helper.val - 1) := by
  intro V
  rw [CanonicalInjectionAxes.product width words bounds]
  exact paulis_comm_resource width _ _ (circuit_fresh width words bounds helper fresh) V

theorem joint (distinct : (words.map Prod.snd).Nodup) (helper : Fin width)
    (fresh : ∀ w ∈ words, w.2 ≠ helper.val) :
    let C := CanonicalSourceExecution.product width words
    let J := C * pad_u width (width - helper.val - 1) σz
    let B := pad_u width (width - helper.val - 1) σx
    J * J = 1 ∧ J * B = -(B * J) ∧ C * J = J * C ∧
      J.conjTranspose = J ∧ B.conjTranspose = B := by
  dsimp only
  have hh : width - helper.val - 1 < width := by have h := helper.isLt; omega
  have hc := commutes width words bounds helper fresh
  have hs := square width words bounds distinct
  have relations := physical_relations hh (CanonicalSourceExecution.product width words) hs hc
  rw [hc σz]
  refine ⟨relations.1, relations.2.1, relations.2.2.1, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hermitian width words bounds distinct, pad_u_conjTranspose]
    have hz : σz.conjTranspose = σz := by
      simpa using! pauliMatrix_adjoint PKind.z
    rw [hz, hc σz]
  · rw [pad_u_conjTranspose]
    congr 1
    exact pauliMatrix_adjoint PKind.x

#verify_clean circuit_bounded
#verify_clean circuit_distinct
#verify_clean circuit_fresh
#verify_clean square
#verify_clean hermitian
#verify_clean commutes
#verify_clean joint

end FormalRV.Compile.CanonicalInjectionRelations
