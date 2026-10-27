import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Consume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Bound

/-!
# Closed parent-cell transition of the A2 candidate: scaffold

This module opens the names for the closed parent-cell transition of the actual repaired candidate body
(`HoareLoop3A2Family.row`, `HoareLoop3A2Lowering.body`, `HoareLoop3State.state`); it declares no
theorem. The transition is to consume the complete conditional source row through both readings, with no
child-correctness premise escaping to the caller; canonical installation is separate.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ClosedCells

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3A2Family (row)
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering (body command)
open HoareLoop3AdderReadout (callEnv)
open HoareLoop3StepValue (fuel)
open HoareLoop3State (state)
open ResourceProof (gDefs)


end FormalRV.Audit.Gidney2025.HoareLoop3A2ClosedCells
