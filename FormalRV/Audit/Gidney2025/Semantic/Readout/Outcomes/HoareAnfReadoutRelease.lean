import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAnfReadoutVent

/-!
# Lookup readout, ANF vent and product release: the cleared label

This module is the place for composing the lookup readout, its ANF vent and the measured product
release, with all discarded records kept as an explicit uniformly weighted mixture. It holds only
the definition `cleared`, the label with the dlog band set to zero; it proves no composition
theorem. The source binding and the caller's arithmetic and control handoffs are separate
obligations.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto)
open FormalRV.Audit.SharedGadgets.HoarePPReleaseCoh (release_superposition_mix)
open HoareLoop1Lowering (mxBase mxCommand ventCommand)
open FormalRV.Audit.SharedGadgets.PPRelease (ppReleaseCom lamCZ wsum relW)
open AnfFold (anfFoldN)
open FormalRV.Audit.SharedGadgets.LookupPP (relAct)

def cleared (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  bandOverW f (fun k ↦ v "dlogBase" + 3 * k) (v "D") 0


end FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease
