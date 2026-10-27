import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1ProductRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1MarginalRules
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1TailRows

/-!
# First-loop window chain over the consumed callee rows

This module sets up the chain of first-loop windows over the callee rows they consume: the section
`Chain` takes, for every window `j < W1`, the parsed copy rows (`gCxCascReq`), product rows
(`g25PowerProductReq`), release rows (`HoarePowerProductRelease.releaseReq`) and readout source rows as
hypotheses. It states no theorem over them. The adder still uses its coherent implementation channel;
its source handoff remains open.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.Loop1MarginalRows

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisForget (forgetRest_smul)
open FormalRV.QParam.Ex1W (bandOverW)
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Coherent HoareLoop1Lowering
open HoareLoop1LookupContract (recordStride)
open HoareLoop1AdderContract (recordBase)
open HoareAddNoCarryCoherent (XCov_of_avoids recs mem_recs)
open HoareXReadoutInstrument (phase)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphSemantic (absoluteContext)
open Loop1ReadoutGraph (values absolute_context_values readout_of_rows)

section Chain

variable (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (x0 y : ι → Nat) (sp : ι → Nat → Bool)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ))
  (copies : ∀ j, j < v "W1" → Block SemanticProof.gCxCascReq ResourceProof.gDefs
    (F + (HoareLoop1CopyContract.width v j + 1))
    (HoareCascadeContract.context c (HoareLoop1CopyContract.values v j))
    (v "dim") (copyCommand v j))
  (products : ∀ j, j < v "W1" → Block TransplantedLeafSpecs.g25PowerProductReq
    TransplantedLeafSpecs.Row.gDefsHere (F + 2) (Loop1ProductRows.context c v j)
    (v "dim") (ppCommand v))
  (releases : ∀ j, j < v "W1" → Block HoarePowerProductRelease.releaseReq
    TransplantedLeafSpecs.Row.gDefsHere (F + 2) (Loop1ProductRows.context c v j)
    (v "dim") (releaseCommand v j))
  (readouts : ∀ j, j < v "W1" → SourceRow row defs (F + 2)
    (absoluteContext c (values v j)) (v "dim") (mxCommand v j))

include hv copies products releases readouts


end Chain


end FormalRV.Audit.Gidney2025.Loop1MarginalRows

namespace FormalRV.Audit.Gidney2025.Loop1MarginalRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Coherent
open HoareLoop1Lowering (command)


end FormalRV.Audit.Gidney2025.Loop1MarginalRows
