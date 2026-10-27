import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Source
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Callees

/-!
# A2 candidate's arithmetic callees: binding scaffold

This module opens the names for closing the A2 candidate's arithmetic callees and binding its
conditional row (`HoareLoop3A2Family.row`) to its parsed body (`HoareLoop3A2Lowering.body`), with the
callee contexts of `HoareLoop3A2Callees`; it declares no theorem. The canonical source, the recursive
parent and the readout outcome obligation remain separate.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Bound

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
open ResourceProof (gDefs)


end FormalRV.Audit.Gidney2025.HoareLoop3A2Bound
