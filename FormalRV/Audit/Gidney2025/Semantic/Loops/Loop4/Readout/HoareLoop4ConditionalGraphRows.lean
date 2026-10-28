import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4ConditionalTailRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4SecondReadoutGraph

/-!
# Conditional graph-readout hypotheses of the fourth step

This module keeps the conditional graph-readout module boundary: its section `Conditional` fixes the layout
and the tail, lookup, comparison and readout rows as variables, and it declares no theorem over them. It
contains no proof that uses callee-body locality, and none of the claims that depended on such proofs; it does
not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025

namespace Loop4ConditionalGraphRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering HoareLoop4StepCoherent HoareLoop4StepComposition
open HoareLoop4StepCells (Layout lk)
open HoareLoop4StepChannel (VentLaw cif_deterministic)
open HoareLoop4StepOutput (records mem_records forget_sum forget_finalBranch)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)
open HoareXReadoutInstrument (phase)
open HoareLoop1Coherent (superOf_congr_amp)
open ResourceProof (gDefs gCmpReq)

open HoareLoop4ConditionalRows (marginal_transport)

section Conditional
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ))
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
  (tailRow : ∀ m1 m m2, m < 2 →
    forgetRest (v "dim") (records v)
      (c_eval (tailCommand v tb) (superOf (v "dim") S
        (fun x ↦ α x * branchPhase v (arrAt aenv "Tanf") (sp x) (a x) (r x) m1 m m2)
        (fun x ↦ g11 v (arrAt aenv "Tanf") (sp x) (a x) (r x) m1 m m2))) =
      forgetRest (v "dim") (records v) (superOf (v "dim") S α
        (fun x ↦ lab0 v (sp x) (accOut v (arrAt aenv "Tanf") (a x) (r x)) (r x))))
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v))
    (v "dim") (lookup2Cmd v aenv))
  (compareRow : underBinders gDefs (F + 1) gCmpReq.binders.tail
    (HoareLoop4CompareConsume.context c v)
    (fun cc ↦ SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))

  (cReadout : Ctx)
  (hReadout : ReadoutGraphAssertions.Values cReadout (Loop4SecondReadoutGraph.values v))
  (hOrigin : cReadout.recBase = 0)
  (readoutRow : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    cReadout (v "dim") (mx2Cmd v))

include h ht tailRow lookupRow compareRow hReadout hOrigin readoutRow


end Conditional


end Loop4ConditionalGraphRows

end FormalRV.Audit.Gidney2025
