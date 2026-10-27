import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PreparedPost
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2TargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2InputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Condition

/-!
# Conditional A2 source row from its callees: scaffold

This module is the place for deriving the parsed candidate conditional row from its consumed arithmetic
callees; it imports the prepared postcondition, target density, exact input and condition modules and
declares no theorem. Canonical installation and the readout source contract are separate audit
obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Source

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3StepValue (fuel)
open HoareLoop3A2Lowering (productC subtractC releaseC backC command)
open HoareLoop3A2Channel (releaseValues backValues)
open HoareLoop3A2Family (row input)
open HoareLoop3A2PostFamily (target)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)


end FormalRV.Audit.Gidney2025.HoareLoop3A2Source
