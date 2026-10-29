import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4AddBackConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4PrefixRows

/-!
# Add-back record band of the fourth step

This module defines `addRecords`, the add-back record band of the fourth step. It contains no proof that uses
callee-body locality, and none of the claims that depended on such proofs; it does not prove the whole-parent
composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4AddBackRows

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

def addRecords (v : String → Nat) : List Nat := recs (nextBase v) (v "f")


section Whole
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
  (sp : ι → Nat → Bool) (acc res : ι → Nat)
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4"))
  (s : ι → Nat) (ha : ∀ x ∈ S, acc x < v "trunc") (hs : ∀ x ∈ S, s x < v "trunc")
  (hfirst : ∀ x ∈ S, t1 v (arrAt aenv "Tanf") (res x) =
    (2 ^ (v "f" + 1) - s x) % 2 ^ (v "f" + 1))
  (hsecond : ∀ x ∈ S, t2 v (arrAt aenv "Tanf") (res x) =
    2 ^ (v "f" + 1) - (v "trunc" - s x))
  (addRow : underBinders gDefs F maskedRow.binders.tail (context c v)
    (fun cc ↦ SProp'.holds gDefs F cc maskedRow.requires →
      BlockAt maskedRow gDefs F cc (v "dim") (condAddCmd v)))

include h hA hB s ha hs hfirst hsecond addRow


end Whole


end FormalRV.Audit.Gidney2025.HoareLoop4AddBackRows
