import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoarePhaseTablePacking
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.MaskedPhaseFlips
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.UnlookPhaseup

/-!
# The masked CZ grid's pair action for the measured lookup-word loop

This module supplies the coherent phase step of the GE2021 measured lookup-word loop: `phaseExponent` is
the exponent the masked CZ grid computes, and `masked_phase_pair` shows that the grid's basis-vector sign
determines its action on arbitrary pairs.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareUnlookPhaseupCoh

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.QParamSpec.BasisCZ
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.ListDriver
open Matrix

/-- The exponent already computed by the maintained masked CZ grid. -/
def phaseExponent (msk : Nat → Nat → Bool) (pl ph nL nH : Nat) (f : Nat → Bool) : Nat :=
  ∑ lo ∈ Finset.range nL, ∑ hi ∈ Finset.range nH,
    if msk lo hi && f (pl + lo) && f (ph + hi) then 1 else 0

/-- The existing grid's basis-vector sign also determines its arbitrary pair action. -/
theorem masked_phase_pair (dim : Nat) (msk : Nat → Nat → Bool) (pl ph nL nH : Nat)
    (hlo : ∀ i, i < nL → pl + i < dim) (hhi : ∀ j, j < nH → ph + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → pl + i ≠ ph + j)
    (f g : Nat → Bool) :
    c_eval (mpfCom dim msk pl ph nL nH) (outerOf dim f g) =
      ((-1 : ℂ) ^ phaseExponent msk pl ph nL nH f *
        star ((-1 : ℂ) ^ phaseExponent msk pl ph nL nH g)) • outerOf dim f g := by
  rw [mpfCom, c_eval_czGridCom]
  exact conj_outerOf_of_scaledBasisAction dim
    (czGridMat dim msk (fun i => pl + i) (fun j => ph + j) nL nH)
    (fun f => (-1 : ℂ) ^ phaseExponent msk pl ph nL nH f)
    (czGridMat_on_basis dim msk (fun i => pl + i) (fun j => ph + j) nL nH hlo hhi hne) f g

#verify_clean masked_phase_pair

end FormalRV.Audit.GidneyEkera2021.HoareUnlookPhaseupCoh
