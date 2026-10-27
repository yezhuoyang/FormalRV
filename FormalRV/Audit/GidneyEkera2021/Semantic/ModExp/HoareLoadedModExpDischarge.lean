import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareModExpPreparationHandoff

/-!
# Namespace for discharging the coherent modular-exponentiation row

This module opens the namespace `HoareLoadedModExpDischarge`, with `HoareLoadedModExpWriters`,
`HoareLoadedPass` and `HoareLoadedModExp` opened, for discharging the parsed coherent
modular-exponentiation row through the source loop. It holds no declarations and does not prove the
discharge.
-/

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
