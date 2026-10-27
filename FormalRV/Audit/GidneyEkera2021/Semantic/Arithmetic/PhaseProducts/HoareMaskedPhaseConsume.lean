import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseFamily
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Index map for consuming the coherent masked-phase row

This module defines `canonical`, which reads a Boolean labelling of the wires as an `Index` of the parsed
masked-phase family: its machine word and the two power-product bands at `ppLow` and `ppHigh`. It is the
index map for consuming the coherent parsed masked-phase row through its family at fiber amplitudes.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open SemanticProof HoareMaskedPhaseFamily
open HoareMaskedPhaseFlips (Values)
open FormalRV.Audit.Gidney2025.HoareConstAddConsume (superOf_reindex superOf_congr_amp)
open FormalRV.Audit.Gidney2025.HoareCascadeConsume (superOf_congr_on)

def canonical (v : String → Nat) (f : Nat → Bool) : Index :=
  (bitWord f (v "dim"), bitWord (fun j ↦ f (v "ppLow" + j)) (2 ^ v "kL"),
    bitWord (fun j ↦ f (v "ppHigh" + j)) (2 ^ v "kH"))

end FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseConsume
