import FormalRV.QParamSpecPPM.GuardedProductionDraft

/-! Printed statement normalization for guarded compiler drafts, preserving the actual
allocator, returned record bindings, guards, and approximation bound. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ContextualAllocation

def normalize {ctx : ProductionDraft.Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : Draft ctx sf st src) : Draft ctx sf st src :=
  { d with
    out := DJTransport.normApp d.out
    conditions env := d.conditions env ∧ AllocatedNormalization.runFragment d.out = true
    produced env h := by
      obtain ⟨P,S,J,hp⟩ := d.produced env h.1
      exact ⟨P,S,J,hp.source, AllocatedNormalization.normApp h.2 hp.allocated, hp.region⟩ }

#verify_clean normalize

end FormalRV.QParamSpecPPM.GuardedProductionDraft
