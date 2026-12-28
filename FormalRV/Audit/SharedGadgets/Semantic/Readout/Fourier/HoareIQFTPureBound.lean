import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticReference
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Shor.EkeraHastad.EkeraHastad

/-!
# The good-pair bound for the pure readout state: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound`
that read no program: `pure_isometry_event_error`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound` keeps the rest.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareIQFTPureBound

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Audit.SharedGadgets.HoareModExpError
  FormalRV.Audit.SharedGadgets.HoareArithmeticReference FormalRV.Audit.SharedGadgets.HoareCosetIQFT
  FormalRV.Audit.SharedGadgets.HoareIQFTIsometry
open FormalRV.Audit.SharedGadgets.HoareIdealOutcome FormalRV.Audit.SharedGadgets.SemanticProof

/-- The diagonal of a pure projector is the Born weight of the vector entry. -/
private theorem pure_diagonal_re {n : Nat} (ψ : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    ((ψ * ψ.conjTranspose) i i).re = Complex.normSq (ψ i 0) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- A shared isometry transports the pure diagonal event bound: no record mixture,
no channel, just the two column vectors before the isometry. -/
theorem pure_isometry_event_error (dim : Nat) (event : Finset (Fin (2 ^ dim)))
    (U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    |(∑ i ∈ event, (((U * ψ) * (U * ψ).conjTranspose) i i).re) -
      ∑ i ∈ event, (((U * φ) * (U * φ).conjTranspose) i i).re| ≤ 2 * Real.sqrt δ := by
  have hp : (∑ i, Complex.normSq ((U * ψ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hψ]
  have hq : (∑ i, Complex.normSq ((U * φ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hφ]
  have heq : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) =
      ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  have he := born_event_sub_le_twice_sqrt event (U * ψ) (U * φ) δ hδ hp hq
    (by rw [heq]; exact hd)
  simpa only [pure_diagonal_re] using he

end FormalRV.Audit.SharedGadgets.HoareIQFTPureBound
