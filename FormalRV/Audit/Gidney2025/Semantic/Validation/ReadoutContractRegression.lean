import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts

/-!
# Why the physical record initialization belongs in the readout precondition

This module gives a concrete reason the physical record initialization belongs in the source
precondition: `dirty_record_defeats_data_only_row` exhibits an input with a dirty record that a
data-only precondition admits but on which the parsed `mzDescending` call fails to reset the
measured wire.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.ReadoutContractRegression

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open MzOutcomes HoareOutcomes

/-- The former data-only precondition admits this input; the real parsed call fails reset. -/
theorem dirty_record_defeats_data_only_row :
    let f : Nat → Bool := fun q ↦ q == 1
    ∃ C : BaseCom 2,
      (FormalRV.QParam.elabAt SemanticProof.gGadgets [] 6 []
        (.call "mzDescending" [.lit 1, .lit 0, .lit 1, .lit 1] .idM)).toBaseCom
          [] 2 [] 0 = some C ∧
      satCells 2 [(0, false)] (outerOf 2 f f) ∧
      ¬ satCells 2 [(0, false)] (c_eval C (outerOf 2 f f)) := by
  dsimp only
  refine ⟨_, mzDescending_lower 2 1 0 1 1 0 [],
    satCells_outerOf _ (by simp) _ _ (by simp) (by simp), ?_⟩
  change ¬ satCells 2 [(0, false)]
    (c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell 2 1 0)
      (c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell 2 0 1)
        (outerOf 2 (fun q ↦ q == 1) (fun q ↦ q == 1))))
  rw [writeCell_pair_channel 2 0 1 (by decide) (by decide)]
  simp only [↓reduceIte, one_smul]
  rw [writeCell_pair_channel 2 1 0 (by decide) (by decide)]
  simp only [↓reduceIte, one_smul]
  intro hs
  have h := meets_of_satCells_pure 2 [(0, false)] (by simp) _ hs (0, false) (by simp)
  simp [FormalRV.Core.update] at h

#verify_clean dirty_record_defeats_data_only_row

end FormalRV.Audit.Gidney2025.ReadoutContractRegression
