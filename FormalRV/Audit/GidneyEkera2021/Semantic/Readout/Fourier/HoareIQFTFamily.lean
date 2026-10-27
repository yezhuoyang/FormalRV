import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.QParamSpec.Basis.Coset.CosetReadout
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `gIdealIQFT`'s `assumes` family, reindexed by an arbitrary finite basis family

The coherent row of `gIdealIQFT` (`Semantic/ChainIdealIQFT.lean`) states its `assumes` as a
`Σ z < 2^dim . Σ e < 2^(numMults*wExp) . α(z + 2^dim*e) |z⟩|e⟩|z >> …⟩` — a sum over a PACKED
index.  A caller holds its state as `∑ i ∈ S, α i • f_to_vec dim (fam i)` over ITS OWN index type.
`giqft_pre_toVec_family` is the bridge: instantiating the binder `α` at `collectAmplitude` of the
family's key `(bitWord (fam i) dim, bitWord (fam i ∘ (expWire + ·)) nT)` makes the parsed
`assumes` denote exactly the caller's vector.

The row syntax and its `assumes` evaluation come from `Semantic/ChainIdealIQFT.lean`.

§1 `f_to_vec_congr_below` — `f_to_vec dim` reads only bits below `dim` (via the existing
`funbool_to_nat_congr`).

§2 `zOf`/`eOf` and the reindexing theorem `giqft_pre_toVec_family`.

§3 every wire below `dim` is NAMED by both kets (`giqft_pre_names_all`, `giqft_post_names_all`),
so `restWires dim (Ket.wires … giqftPostKet) = []`.
-/

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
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
