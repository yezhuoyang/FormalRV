import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4PhaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-!
# Both phaseup grids on the fourth step's thirteenth-stage labels

This module applies both phaseup grids on the step's thirteenth-stage labels, whose records are fixed:
`phaseA_step` and `phaseB_step` multiply each member's amplitude by the grid's masked-phase signs over the
records that read `1`. It contains no proof that uses callee-body locality, and none of the claims that
depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4TailRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Basis (mix cEval_mix)
open HoareAddNoCarryCoherent (recs mem_recs XCov_of_avoids)
open HoareLoop4StepCoherent HoareLoop4StepChannel HoareLoop4StepLowering
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4StepComposition (tailCommand branchPhase all_phases_cancel)
open HoareLoop4StepOutput (records forget_finalBranch)
open HoareLoop1Coherent (superOf_congr_amp)
section Tail
variable {ι : Type} (v : String → Nat) (h : Layout v)
  (tanf tb : Nat → Nat)
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)

include h

theorem phaseA_step (m1 m m2 : Nat) (hm : m < 2) :
    c_eval (phaseACmd v tb)
        (superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2)) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if m1.testBit b then ventSign v tb (v "tOff" * 4096) b
          (g13 v tanf (sp x) (a x) (r x) m1 m m2) else 1)
        (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  obtain ⟨_, _, _, _, _, hpc⟩ := split_geo v h
  have hd := h.band_dim
  apply HoareLoop4PhaseConsume.vent_grid v tb _ _ (by omega) (by omega) S α _
    (fun b ↦ m1.testBit b)
  intro x hx b hb
  change g13 v tanf (sp x) (a x) (r x) m1 m m2 (mx1Base v + b) = _
  rw [g13_record v tanf (sp x) (a x) (r x) h m1 m m2 _ (by omega)]
  exact g11_mx1 v tanf (sp x) (a x) (r x) h m1 m m2 b hm hb

theorem phaseB_step (m1 m m2 : Nat) :
    c_eval (phaseBCmd v tb)
        (superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2)) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if (if m = 0 then false else m2.testBit b) then
          ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
            (g13 v tanf (sp x) (a x) (r x) m1 m m2) else 1)
        (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  obtain ⟨_, _, _, _, _, hpc⟩ := split_geo v h
  have hd := h.band_dim
  apply HoareLoop4PhaseConsume.vent_grid v tb _ _ (by omega) (by omega) S α _
    (fun b ↦ if m = 0 then false else m2.testBit b)
  intro x hx b hb
  rw [g13_record v tanf (sp x) (a x) (r x) h m1 m m2 _ (by omega)]
  exact g11_mx2 v tanf (sp x) (a x) (r x) h m1 m m2 b hb


end Tail

#verify_clean phaseA_step
#verify_clean phaseB_step

end FormalRV.Audit.Gidney2025.HoareLoop4TailRows
