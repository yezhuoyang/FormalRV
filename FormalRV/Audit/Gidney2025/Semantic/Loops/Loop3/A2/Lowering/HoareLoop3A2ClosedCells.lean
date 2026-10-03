import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Consume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Bound

/-! Closed parent-cell transition for the actual repaired candidate body.
The transition consumes the complete conditional source row through both readings;
no child-correctness premise escapes to the caller. Canonical installation is separate. -/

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
