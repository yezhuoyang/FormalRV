import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareModExpPreparationHandoff

/-! Discharge the parsed coherent modular-exponentiation row using the existing source loop.
The input family includes every spectator, exponent and arithmetic word. The normalized
record mixture is retained until the existing source postcondition forgets those records. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpDischarge
open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open HoareLoadedModExpWriters HoareLoadedPass HoareLoadedModExp
open ResourceProof (geDefs geModExpReq geTopReq measLaChainN)


end FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpDischarge
