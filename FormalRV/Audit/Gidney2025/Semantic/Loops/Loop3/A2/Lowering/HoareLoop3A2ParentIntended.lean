import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning

/-!
# A2 step's conditional row against the parent table law: scaffold

This module opens the names for showing that the repaired step's consumed conditional row implements the
contribution specified by the actual parent table law at the actual inner-loop call
(`HoareLoop3TableAgreement.contribution`, `intended_result`); it declares no theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ParentIntended

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop3A2Calls (candidate)
open HoareLoop3Layout (values)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3TableAgreement (fuel contribution intended_result)
open HoareLoop3State (state)
open HoareLoop3Address (copied)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)


end FormalRV.Audit.Gidney2025.HoareLoop3A2ParentIntended
