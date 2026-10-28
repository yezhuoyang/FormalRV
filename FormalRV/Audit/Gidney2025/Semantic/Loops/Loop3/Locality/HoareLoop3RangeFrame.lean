import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentRange
import FormalRV.QParamSpec.Hoare.Record.RecordPackedMarginal

/-!
# Step layout at every executed third-loop iteration

This module keeps source interfaces and geometry for the third loop's inner range. Its theorem `step_layout`
gives the step's `StepLayout` at every executed iteration `(u + 2, k)` from the parsed loop row's `requires`.
It contains no caller proof that uses a callee body or callee-body locality, and none of the semantic claims
that depended on such proofs; the composition is to be rebuilt through parsed pre/postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RangeFrame

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (values slot)
open HoareLoop3InnerState (inner)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3InnerFamilyStep (records records_length records_succ)
open HoareLoop3InnerMarginal (usedScratch)
open HoareLoop3CoherentRange (familyState)
open ResourceProof (gDefs)

theorem step_layout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    HoareLoop3LookupContract.StepLayout (values v (u + 2) k) := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hv' := HoareLoop3CoherentInnerCall.call_context_values c v (u + 2) k hv
  exact HoareLoop3LookupContract.step_layout F
    (HoareLoop3A2ParentCall.context c v (u + 2) k) (values v (u + 2) k) hv'
    (HoareLoop3Layout.step_requires F _ v h (u + 2) k (by omega) (by omega) hk hv')


#verify_clean step_layout

end FormalRV.Audit.Gidney2025.HoareLoop3RangeFrame
