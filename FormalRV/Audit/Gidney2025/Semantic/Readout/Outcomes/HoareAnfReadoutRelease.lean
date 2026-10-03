import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAnfReadoutVent

/-! Compose the lookup readout, its ANF vent, and the measured product release.
All discarded records remain an explicit uniformly weighted mixture. The source
binding and the caller's arithmetic/control handoffs are separate obligations. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Examples.Lookup.SegCohGeneric (mix)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_superposition_mix)
open HoareLoop1Lowering (mxBase mxCommand ventCommand)
open PPRelease (ppReleaseCom lamCZ wsum relW)
open AnfFold (anfFoldN)
open LookupPP (relAct)

def cleared (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  bandOverW f (fun k ↦ v "dlogBase" + 3 * k) (v "D") 0


end FormalRV.Audit.Gidney2025.HoareAnfReadoutRelease
