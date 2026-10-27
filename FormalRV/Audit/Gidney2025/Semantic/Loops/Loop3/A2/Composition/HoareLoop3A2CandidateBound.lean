import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Bound
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2DefEnv

/-!
# Complete A2 candidate row: binding scaffold

This module opens the names for binding the complete candidate row (`HoareLoop3A2Family.row`) to its own
parsed definitions (`HoareLoop3A2DefEnv.defs`) and actual circuit body (`HoareLoop3A2Lowering.body`); it
declares no theorem. Canonical installation, parent composition and readout contract use remain
separate.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2CandidateBound

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop3StepValue (fuel)
open HoareLoop3A2Family (row)
open HoareLoop3A2Lowering (command body)
open HoareLoop3A2Calls (candidate)
open HoareLoop3AdderReadout (callEnv)
open HoareLoop3A2Callees (subContext releaseContext backContext)
open HoareLoop3A2DefEnv (defs)


end FormalRV.Audit.Gidney2025.HoareLoop3A2CandidateBound
