import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAnfReadoutVent

/-!
# Lookup readout, ANF vent and product release: the cleared label

This module is the place for composing the lookup readout, its ANF vent and the measured product release,
with all discarded records kept as an explicit uniformly weighted mixture. It holds only the definition
`cleared`, the label with the dlog band set to zero; it proves no composition theorem. The source binding
and the caller's arithmetic and control handoffs are separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_superposition_mix)
open HoareLoop1Lowering (mxBase mxCommand ventCommand)
open PPRelease (ppReleaseCom lamCZ wsum relW)
open AnfFold (anfFoldN)
open LookupPP (relAct)

def cleared (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  bandOverW f (fun k ↦ v "dlogBase" + 3 * k) (v "D") 0


end FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease
