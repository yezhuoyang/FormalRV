import FormalRV.QParamSpec.Basis.Coset.CosetReadout
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex
import FormalRV.Verifier.ProofGate

/-!
# `gIdealIQFT`'s `assumes` family: `f_to_vec` reads only below `dim`

The coherent row of `gIdealIQFT` (`ChainIdealIQFT`) states its `assumes` as a sum over a packed index,
`Σ z < 2^dim . Σ e < 2^(numMults*wExp) . α(z + 2^dim*e) |z⟩|e⟩|z >> …⟩`, while a caller holds its state as
`∑ i ∈ S, α i • f_to_vec dim (fam i)` over its own index type; the bridge instantiates `α` at
`collectAmplitude` of the family's key. This module proves the first step, `f_to_vec_congr_below`:
`f_to_vec dim` reads only bits below `dim` (the existing `funbool_to_nat_congr`, lifted). The reindexing
theorem (§2) and the fact that both kets name every wire below `dim` (§3) are not stated in this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (collectAmplitude sum_collectAmplitude)
open Matrix

/-! ## §1 `f_to_vec` READS ONLY BELOW `dim` -/

/-- `f_to_vec dim` reads only bits `[0, dim)` (the existing `funbool_to_nat_congr`, lifted). -/
theorem f_to_vec_congr_below (dim : Nat) (f g : Nat → Bool) (h : ∀ i, i < dim → f i = g i) :
    f_to_vec dim f = f_to_vec dim g := by
  unfold f_to_vec
  rw [funbool_to_nat_congr dim f g h]

/-! ## §2 THE REINDEXING THEOREM -/

/-! ## §3 EVERY WIRE BELOW `dim` IS NAMED -/

#verify_clean f_to_vec_congr_below

end FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily
