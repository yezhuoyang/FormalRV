import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2CandidateBound
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Physical

/-! The candidate's complete semantic row includes physical-state preservation.
The conditional post and the source's outcome clause concern the same actual command. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Semantic

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop3StepValue (fuel)
open HoareLoop3A2Family (row)
open HoareLoop3A2DefEnv (defs)
open HoareLoop3A2Condition (condition source_fields)
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering (command)
open HoareLoop3AdderReadout (callEnv)


end FormalRV.Audit.Gidney2025.HoareLoop3A2Semantic
