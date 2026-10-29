import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4LookupContinue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4SubConsume

/-!
# Subtraction record-band bounds of the fourth step

This module defines `subRecords`, the subtraction record band of the fourth step, and `sub_records_bounds`
shows that it lies in the step's records and below `dim`. It contains no proof that uses callee-body locality,
and none of the claims that depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4PrefixRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepComposition (subTail flagBranches)
open HoareLoop4StepOutput (records mem_records forget_mix forget_sum forget_conditionalBranch)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4LookupContract (values)
open HoareLoop4AdderReadout (recordBase)
open HoareLoop4SubConsume (context)
open ResourceProof (gDefs)

def subRecords (v : String → Nat) : List Nat := recs (recordBase v) (v "f")

theorem sub_records_bounds (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q ∈ subRecords v) : q ∈ records v ∧ q < v "dim" := by
  obtain ⟨j, hj, rfl⟩ := (mem_recs _ _ _).mp hq
  have hg := bands v h
  have hd := h.band_dim
  exact ⟨(mem_records v _).mpr ⟨by omega, by omega⟩, by omega⟩


section Rows
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ))
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (acc res : ι → Nat)
  (lookupRow : Block LookupPP.gLookupPPReq gDefs (HoareLookupWriters.fuel F (values v))
    (HoareLookupWriters.argumentCtx c (values v)) (v "dim") (lookup1Cmd v aenv))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail (context c v)
    (fun cc ↦ SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))

include h ht lookupRow subRow


end Rows

#verify_clean sub_records_bounds

end FormalRV.Audit.Gidney2025.HoareLoop4PrefixRows
