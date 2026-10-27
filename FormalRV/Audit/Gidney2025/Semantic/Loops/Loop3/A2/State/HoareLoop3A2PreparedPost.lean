import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2WorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Footprint

/-!
# A2 prepared-postcondition namespace without declarations

This module opens the namespace `HoareLoop3A2PreparedPost` over the A2 lowering, channel, family and footprint
modules and declares nothing. The statement that the actual input evolves to the selected family on the exact
parsed output footprint is not proved here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2PreparedPost

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (values backBase productC subtractC releaseC backC command)
open HoareLoop3A2Channel (releaseValues backValues output)
open HoareLoop3A2Family (row input indices context ampIdx)
open HoareLoop3A2Admission (label)
open HoareLoop3State (recordCount)
open HoareModAddBackChain (wrap)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)


end FormalRV.Audit.Gidney2025.HoareLoop3A2PreparedPost
