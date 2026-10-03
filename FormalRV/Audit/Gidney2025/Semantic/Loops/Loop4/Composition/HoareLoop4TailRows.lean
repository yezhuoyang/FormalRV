import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4PhaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-! Both phase loops consume their parsed masked-phase rows.

Reviewed proofs using callee-body locality, and their dependent claims,
were removed on 2026-09-25. Whole-parent composition remains open.
See the semantic gap map for the remaining assertion-based proof work. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4TailRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohGeneric (mix cEval_mix)
open HoareAddNoCarryCoherent (recs mem_recs XCov_of_avoids)
open HoareLoop4StepCoherent HoareLoop4StepChannel HoareLoop4StepLowering
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4StepComposition (tailCommand branchPhase all_phases_cancel)
open HoareLoop4StepOutput (records forget_finalBranch)
open HoareLoop1Coherent (superOf_congr_amp)
open TransplantedLeafSpecs (g25MaskedPhaseFlipsReq)
open TransplantedLeafSpecs.Row (gDefsHere)

def PhaseRows (Fu : Nat) (c : Ctx) (v : String → Nat) (tb : Nat → Nat) (base : Nat) : Prop :=
  ∀ b < v "f" + 1, Block g25MaskedPhaseFlipsReq gDefsHere (Fu + 1)
    (HoareLoop4PhaseConsume.context c v base b) (v "dim")
    (HoareLoop4PhaseConsume.command v tb base b)

section Tail
variable {ι : Type} (Fu : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (tanf tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)

include h ht

theorem phaseA_step (rows : PhaseRows Fu c v tb (v "tOff" * 4096)) (m1 m m2 : Nat) (hm : m < 2) :
    c_eval (phaseACmd v tb)
        (superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2)) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if m1.testBit b then ventSign v tb (v "tOff" * 4096) b
          (g13 v tanf (sp x) (a x) (r x) m1 m m2) else 1)
        (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hd := h.band_dim
  apply HoareLoop4PhaseConsume.vent_fold Fu c v h tb ht _ _ (by omega) S α _
    (fun b ↦ m1.testBit b) _ rows _ le_rfl
  intro x hx b hb
  change g13 v tanf (sp x) (a x) (r x) m1 m m2 (mx1Base v + b) = _
  rw [g13_record v tanf (sp x) (a x) (r x) h m1 m m2 _ (by omega)]
  exact g11_mx1 v tanf (sp x) (a x) (r x) h m1 m m2 b hm hb

theorem phaseB_step
    (rows : PhaseRows Fu c v tb ((v "tOff" + 2 ^ v "w4") * 4096)) (m1 m m2 : Nat) :
    c_eval (phaseBCmd v tb)
        (superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2)) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if (if m = 0 then false else m2.testBit b) then
          ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
            (g13 v tanf (sp x) (a x) (r x) m1 m m2) else 1)
        (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hd := h.band_dim
  apply HoareLoop4PhaseConsume.vent_fold Fu c v h tb ht _ _ (by omega) S α _
    (fun b ↦ if m = 0 then false else m2.testBit b) _ rows _ le_rfl
  intro x hx b hb
  rw [g13_record v tanf (sp x) (a x) (r x) h m1 m m2 _ (by omega)]
  exact g11_mx2 v tanf (sp x) (a x) (r x) h m1 m m2 b hb


end Tail

#verify_clean phaseA_step
#verify_clean phaseB_step

end FormalRV.Audit.Gidney2025.HoareLoop4TailRows
