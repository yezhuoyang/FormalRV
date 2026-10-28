import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseFlips
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# The parsed masked-phase family as labelled vectors

This module sets up the parsed spectator-scoped masked-phase family as a finite family of labelled
vectors: `Index` labels a member by its machine word and its two power-product bands, and `sign` is the
member's phase, `-1` raised to the number of table-selected cells whose two bits are both set.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseFamily

open scoped BigOperators Classical
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open SemanticProof
open HoareMaskedPhaseFlips (Values names)

abbrev Index := Nat × Nat × Nat

noncomputable def sign (v : String → Nat) (tb : Nat → Nat) (p : Index) : ℂ :=
  (-1 : ℂ) ^ (∑ i ∈ Finset.range (2 ^ v "kL"), ∑ j ∈ Finset.range (2 ^ v "kH"),
    bitN (tb (v "tOff" + i)) j * bitN p.2.1 i * bitN p.2.2 j)

end FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseFamily
