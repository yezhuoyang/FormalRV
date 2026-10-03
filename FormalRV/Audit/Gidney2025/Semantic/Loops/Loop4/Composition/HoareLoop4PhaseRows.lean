import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4TailRows

/-! The actual masked-phase source contract supplies both fourth-step vent row families. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4PhaseRows

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open TransplantedLeafSpecs TransplantedLeafSpecs.Row
open HoareLoop4PhaseConsume (context values context_values command)
open HoareLoop4TailRows (PhaseRows)

theorem rows (F : Nat) (c : Ctx) (v : String → Nat) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (base : Nat) :
    PhaseRows F c v tb base := by
  intro b _
  exact HoareMaskedPhaseConsume.source_row F (context c v base b) (values v base b)
    (context_values c v base b) tb ht

#verify_clean rows

end FormalRV.Audit.Gidney2025.HoareLoop4PhaseRows
