import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-! Actual lookup continuation and its record-band bounds.

Reviewed proofs using callee-body locality, and their dependent claims,
were removed on 2026-09-25. Whole-parent composition remains open.
See the semantic gap map for the remaining assertion-based proof work. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupContinue

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout lk)
open HoareLoop4StepComposition (subTail)
open HoareLoop4StepOutput (records mem_records)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4LookupContract (values)
open HoareLoop4AdderReadout (recordBase)
open ResourceProof (gDefs)

noncomputable def continuation (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") := .useq (subCmd v) (subTail v aenv tb)

def lookupRecords (v : String → Nat) : List Nat := recs (v "cb") (lk v)

theorem lookup_records_bounds (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q ∈ lookupRecords v) : q ∈ records v ∧ q < v "dim" := by
  obtain ⟨j, hj, rfl⟩ := (mem_recs _ _ _).mp hq
  have hg := bands v h
  have hd := h.band_dim
  exact ⟨(mem_records v _).mpr ⟨by omega, by omega⟩, by omega⟩


#verify_clean lookup_records_bounds

end FormalRV.Audit.Gidney2025.HoareLoop4LookupContinue
