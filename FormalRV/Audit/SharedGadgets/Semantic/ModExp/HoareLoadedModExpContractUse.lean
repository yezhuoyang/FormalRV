import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExpWriters

/-!
# Encoding a finite input family into the modular-exponentiation amplitude binder

This module prepares the use of the outer arithmetic specification as a contract hypothesis, without
a correctness theorem for the command body. An arbitrary finite input family is encoded into the
source amplitude binder (`amplitudeContext`) through the source amplitude index `sourceIndex`, which
is injective on its bounded binders (`sourceIndex_injective`), so collisions and complex phases are
kept.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareLoadedModExpContractUse

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.SharedGadgets.HoareLoadedModExpWriters

def amplitudeContext (c : Ctx) (β : Nat → ℂ) : Ctx :=
  { c with amps := ("α", β) :: c.amps }

def sourceIndex (v : String → Nat) : Index4 → Nat :=
  pack4 (2 ^ v "dim") (2 ^ (v "numMults" * v "wExp")) (2 ^ v "bits")

/-- The actual source amplitude index is injective on its bounded binders. -/
theorem sourceIndex_injective (v : String → Nat) :
    Set.InjOn (sourceIndex v) (↑(familyIndices v) : Set Index4) :=
  pack4_injective_on _ _ _ _

#verify_clean sourceIndex_injective
#verify_clean specTriple_of_guarded_prepared

end FormalRV.Audit.SharedGadgets.HoareLoadedModExpContractUse
