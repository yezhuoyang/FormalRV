import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareFourierReference
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTRequires
import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.QParamSpec.Basis.RecordStateValidity

/-!
# Cain–Xu reference validity from the top row

This module derives the normalization of the Cain–Xu references from the existing arithmetic permutations
and the IQFT isometry: `arithmetic_normalized_of_top` normalizes the arithmetic reference and
`fourier_validState_of_top` shows the Fourier reference is a valid state, both at a context admitted by the
parsed top row. Normalization is not an extra premise on the program or its output.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareReferenceValidity
open scoped BigOperators Classical ComplexOrder
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisUniformSupport FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParamSpec.BasisRecordStateValidity FormalRV.QParamSpec.BasisForget
open HoareArithmeticReference HoareFourierReference HoarePreparationModExp
open HoareStraddledModExp
open GidneyEkera2021.HoareModExpError GidneyEkera2021.HoareLoadedNormalization
open ProgramProof (cxDefs cxTopReq)

theorem arithmetic_normalized_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (T : Nat → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    (∑ i, Complex.normSq (arithmeticVector v T i 0)) = 1 := by
  have hg := HoareModExpInputLayout.topGeometry_of_top F c v hv htop
  have hp := (HoarePreparationRequires.conditions_of_top (F + 2) c v hv htop).1
  have hw := HoareArithmeticAdmission.windows_of_top F c v hv htop
  have hq := HoareIQFTRequires.conditions_of_top (F + 4) c v hv htop
  have hfitM : v "expWire" + v "numMults" * v "wExp" ≤ v "dim" := hq.band_fits
  have hfit : v "expWire" + (v "nA" + v "ehL") ≤ v "dim" := by have := hq.cover; omega
  have hwin : max (v "bits") (v "numWinMul" * v "wMul") ≤ 2 * v "bits" + 1 := by
    rw [max_le_iff]; exact ⟨by omega, by simpa [hg.width] using! hw.2⟩
  have hPW : v "pBase" + max (v "bits") (v "numWinMul" * v "wMul") ≤ v "wBase" := by
    have := hg.data_work; rw [hg.width] at this; omega
  have hWE : v "wBase" + max (v "bits") (v "numWinMul" * v "wMul") ≤ v "expWire" := by
    have := hg.work_ancilla; have := hg.ancilla_zone; have := hg.zone_scratch
    have := hg.scratch_order; have := hg.scratch_exponent
    rw [hg.width] at *; omega
  have hN : 1 < v "N" := hp.modulus_gt_one
  have horder : v "pBase" ≤ v "wBase" := by omega
  have hinit := ideal_index_injectiveF (v "dim") (v "bits") (v "cm") (v "N") (v "wExp")
    (v "pBase") (v "wBase") (v "expWire") (v "nA" + v "ehL") (fun _ _ ↦ 0) 0
    (update (fun _ ↦ false) (v "ctrlWire") true)
    (by omega) hp.coset_capacity hp.work_disjoint
    (by have := le_max_left (v "bits") (v "numWinMul" * v "wMul"); omega) hfit
  have hinj : Function.Injective (fun a : ExpIndex v ↦
      funbool_to_nat (v "dim") (arithmeticFamily v T a)) := by
    intro a b hab
    apply hinit
    simp only [initial_familyF (v "bits") (v "cm") (v "N") (v "wExp") (v "pBase") (v "wBase")
      (v "expWire") (v "nA" + v "ehL") (fun _ _ ↦ 0) _ hN horder]
    exact modexp_fold_index_injective (v "dim") (v "bits") (v "wExp") (v "wMul")
      (v "numMults") (v "numWinMul") (v "tSize") (v "pBase") (v "wBase")
      (v "expWire") (v "numMults" * v "wExp") T hPW hWE hfitM (le_refl _)
      (v "numMults") (le_refl _) _ _ hab
  have hcard : 0 < (Finset.univ : Finset (ExpIndex v)).card := by
    simp only [ExpIndex, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; positivity
  have hc : Complex.normSq ((1 / (2 ^ v "cm" : Nat) : ℂ) *
      (Real.sqrt 2 / 2 : ℂ) ^ (v "nA" + v "ehL")) =
      1 / ((Finset.univ : Finset (ExpIndex v)).card : ℝ) := by
    simpa only [ExpIndex, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using!
      two_coset_amplitude_weight (v "cm") (v "nA" + v "ehL")
  exact family_normalized (v "dim") Finset.univ _ _ hcard hinj.injOn hc

theorem fourier_validState_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (T : Nat → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    ValidState (fourierDensity v T) := by
  have hq := HoareIQFTRequires.conditions_of_top (F + 4) c v hv htop
  let U := GidneyEkera2021.SemanticProof.giqftMat
    (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA")
  let a : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ := arithmeticVector v T
  have hU := GidneyEkera2021.HoareIQFTIsometry.giqftMat_isometry
    (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA") Nat.one_pos hq.nA_pos
    (Nat.mod_one _) (by have := hq.ehL_pos; omega) (by have := hq.ehL_le; omega)
    (by have := hq.cover; have := hq.band_fits; omega)
  have hd : fourierDensity v T = (U * a) * (U * a)ᴴ := by
    change (U * (a * aᴴ)) * Uᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hd]
  apply pure_validState
  rw [sum_normSq_isometry U hU]
  exact arithmetic_normalized_of_top F c v T hv htop

#verify_clean arithmetic_normalized_of_top
#verify_clean fourier_validState_of_top
end FormalRV.Audit.CainXu2026.HoareReferenceValidity
