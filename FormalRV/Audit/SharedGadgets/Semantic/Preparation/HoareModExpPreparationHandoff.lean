import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExpContractUse
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareCoherentPrepRows
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareSuccessRequires

/-!
# The two-coset preparation as an input of the modular-exponentiation row

This module shows that the program's two-coset preparation is an instance of the parsed
modular-exponentiation input assertion: `preparationKey` maps a preparation index
(`PreparationIndex`: the exponent word and the two coset seeds) to a source family index, and
`preparation_key_admitted` proves that both coset seeds fit the source binders. The output
transition is to be taken from that row as a hypothesis, without its implementation correctness
theorem.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareModExpPreparationHandoff

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.QParam.Ex1 FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.Audit.SharedGadgets.HoareLoadedModExpWriters
  FormalRV.Audit.SharedGadgets.HoareLoadedModExpContractUse
  FormalRV.Audit.SharedGadgets.HoareLoadedPreparation
open FormalRV.Audit.SharedGadgets.HoareLoadedNormalization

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

end FormalRV.Audit.SharedGadgets.HoareModExpPreparationHandoff
