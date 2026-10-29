import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpContractUse
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass

/-!
# The two-coset preparation as an input of the modular-exponentiation row

This module shows that the program's two-coset preparation is an instance of the parsed
modular-exponentiation input assertion: `preparationKey` maps a preparation index (`PreparationIndex`:
the exponent word and the two coset seeds) to a source family index, and `preparation_key_admitted`
proves that both coset seeds fit the source binders. The output transition is to be taken from that row
as a hypothesis, without its implementation correctness theorem.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareModExpPreparationHandoff

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParam.Ex1 FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open HoareLoadedModExpWriters HoareLoadedModExpContractUse HoareLoadedPreparation
open HoareLoadedNormalization
open ResourceProof (geDefs geModExpReq)

abbrev PreparationIndex (v : String → Nat) :=
  (Fin (2 ^ (v "numMults" * v "wExp")) × Fin (2 ^ v "cm")) × Fin (2 ^ v "cm")

def preparationKey (v : String → Nat) (a : PreparationIndex v) : Index4 :=
  (0, a.1.1.val, 1 + a.1.2.val * v "N", a.2.val * v "N")

/-- Both physical coset seeds, including the second seed, fit the actual source
binders. The strict bound uses the source modulus and finite-register capacity. -/
theorem preparation_key_admitted (v : String → Nat)
    (hN : 1 < v "N") (hcap : v "N" * 2 ^ v "cm" ≤ 2 ^ v "bits")
    (a : PreparationIndex v) : preparationKey v a ∈ familyIndices v := by
  have hx := a.1.2.isLt
  have hy := a.2.isLt
  have hxmul := Nat.mul_le_mul_right (v "N") (Nat.succ_le_of_lt hx)
  have hymul := Nat.mul_le_mul_right (v "N") (Nat.succ_le_of_lt hy)
  have hp : 1 + a.1.2.val * v "N" < 2 ^ v "bits" := by nlinarith
  have hw : a.2.val * v "N" < 2 ^ v "bits" := by nlinarith
  simpa only [preparationKey, familyIndices, indices4, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_range] using
    (show 0 < 2 ^ v "dim" ∧ a.1.1.val < 2 ^ (v "numMults" * v "wExp") ∧
      1 + a.1.2.val * v "N" < 2 ^ v "bits" ∧ a.2.val * v "N" < 2 ^ v "bits" from
      ⟨Nat.two_pow_pos _, a.1.1.isLt, hp, hw⟩)

#verify_clean preparation_key_admitted


-- This handoff must keep consuming the parsed row instead of falling back to
-- the stronger, already proved implementation channel for modular arithmetic.

end FormalRV.Audit.GidneyEkera2021.HoareModExpPreparationHandoff
