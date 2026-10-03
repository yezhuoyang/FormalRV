import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4WholeTailRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4ProductTailRows

/-! Retained whole-step product module boundary.

Reviewed proofs using callee-body locality, and their dependent claims,
were removed on 2026-09-25. Whole-parent composition remains open.
See the semantic gap map for the remaining assertion-based proof work. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4WholeProductRows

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
open HoareLoop4TailRows (PhaseRows)
open HoareLoop4ProductTailRows (ProductRows ReleaseRows)

section Whole
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ)) {ι : Type} (S : Finset ι) (α : ι → ℂ)
  (sp : ι → Nat → Bool) (acc res : ι → Nat)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ))
  (hsp : ∀ x ∈ S, ∀ q, v "cb" ≤ q → q < v "dim" → sp x q = false)
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4"))
  (s : ι → Nat) (ha : ∀ x ∈ S, acc x < v "trunc") (hs : ∀ x ∈ S, s x < v "trunc")
  (hfirst : ∀ x ∈ S, t1 v (arrAt aenv "Tanf") (res x) =
    (2 ^ (v "f" + 1) - s x) % 2 ^ (v "f" + 1))
  (hsecond : ∀ x ∈ S, t2 v (arrAt aenv "Tanf") (res x) =
    2 ^ (v "f" + 1) - (v "trunc" - s x))
  (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (phaseRowsA : PhaseRows F c v tb (v "tOff" * 4096))
  (phaseRowsB : PhaseRows F c v tb ((v "tOff" + 2 ^ v "w4") * 4096))
  (productRows : ProductRows F c v) (releaseRows : ReleaseRows F c v)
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

include h ht hv hsp hA hB s ha hs hfirst hsecond htb phaseRowsA phaseRowsB
  productRows releaseRows
  addRow secondLookupRow compareRow


end Whole


end FormalRV.Audit.Gidney2025.HoareLoop4WholeProductRows
