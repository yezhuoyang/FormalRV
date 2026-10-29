import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4AddBackRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4ConditionalTailRows

/-!
# Whole-step tail hypotheses of the fourth step

This module keeps the whole-step tail module boundary: its section `Whole` fixes the layout and the tail,
add-back, second lookup and comparison rows as variables, and it declares no theorem over them. It contains no
proof that uses callee-body locality, and none of the claims that depended on such proofs; it does not prove
the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4WholeTailRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepComposition
open HoareLoop4StepChannel (VentLaw flag_copy_step flag_readout_step)
open HoareLoop4StepOutput (records mem_records forget_sum forget_conditionalBranch)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4AdderReadout (nextBase)
open HoareXReadoutInstrument (phase)
open HoareLoop4AddBackConsume (context addback_marginal)
open HoareConstAddCoherent (maskedRow)
open ResourceProof (gDefs)

open HoareLoop4AddBackRows (addRecords)


section Whole
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ)) {ι : Type} (S : Finset ι) (α : ι → ℂ)
  (sp : ι → Nat → Bool) (acc res : ι → Nat)
  (tailRow : ∀ m1 m m2, m < 2 →
    forgetRest (v "dim") (records v)
      (c_eval (tailCommand v tb) (superOf (v "dim") S
        (fun x ↦ α x * branchPhase v (arrAt aenv "Tanf") (sp x) (acc x) (res x) m1 m m2)
        (fun x ↦ g11 v (arrAt aenv "Tanf") (sp x) (acc x) (res x) m1 m m2))) =
      forgetRest (v "dim") (records v) (superOf (v "dim") S α
        (fun x ↦ lab0 v (sp x) (accOut v (arrAt aenv "Tanf") (acc x) (res x)) (res x))))
  (addRow : underBinders gDefs F maskedRow.binders.tail (context c v)
    (fun cc ↦ SProp'.holds gDefs F cc maskedRow.requires →
      BlockAt maskedRow gDefs F cc (v "dim") (condAddCmd v)))
  (secondLookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v))
    (v "dim") (lookup2Cmd v aenv))
  (compareRow : underBinders gDefs (F + 1) ResourceProof.gCmpReq.binders.tail
    (HoareLoop4CompareConsume.context c v)
    (fun cc ↦ SProp'.holds gDefs (F + 1) cc ResourceProof.gCmpReq.requires →
      BlockAt ResourceProof.gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))

include h ht tailRow addRow secondLookupRow compareRow

 


end Whole


end FormalRV.Audit.Gidney2025.HoareLoop4WholeTailRows
