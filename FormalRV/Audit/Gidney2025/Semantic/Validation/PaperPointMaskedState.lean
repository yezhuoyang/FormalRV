import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointAccumulator
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopWordMass

/-!
# The masked state at the RSA-2048 paper point (finding S2, stage 6, theorems T5 and T6)

`Composition.Success.MaskedStateDistance.wordDist_eA_eI_le_of_top` (T5) and
`Composition.Success.TopWordMass.sqrt_progMass_ge_of_top` (T5 with T6) read the parsed `requires` and
nothing else: the reconstruction law `CrtUnits` is its 65th conjunct (finding S12). At the paper point the `requires` is proved (`PaperPointRequires`), so no hypothesis is left:

* `paper_point_masked_distance`: the program's masked state and the ideal masked state are at
  squared distance at most `2 · 168516 / 2^28` (about `1.26e-3`);
* `paper_point_sqrt_progMass`: `√progMass ≥ √(wordMass eI) − √(2 · 168516 / 2^28)`, the readout
  on both sides the program's own;
* `paper_point_sqrt_loss`: that loss is at most `71/2000 = 0.0355`.

The event of `progMass` and `wordMass` is the parsed `outcomes` event `goodM`: the good-pair test
at the two readout words as recorded, the measured frequencies (finding S14).

What is still open between this and the success bound is the ideal word's mass `wordMass (eI)`
itself (theorem T7 and the paper's Assumption 2).
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.PaperPointMaskedState

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ResourceProof (gDefs)
open WitnessPoint (gAdmDefs_is_gDefs gAdmTopReq_is_gTopReq)
open PaperPointTables (TR pctx tables_at pctx_rbase pv_P pv_w1 pv_W1 pv_W4 pv_f pv_trunc
  pv_maskBits pv_top)
open PaperPointRequires (paper_point_satisfies_parsed_requires)
open TopFramed (trow trow_requires eA eI accDelta devDelta_paper_point wordDist wordMass progMass
  wordDist_eA_eI_le_of_top sqrt_progMass_ge_of_top)

/-- the parsed `requires` at the point, at a fuel that covers the residue labels -/
theorem paper_point_requires : SProp'.holds gDefs (0 + 44000) pctx trow.requires := by
  have h := paper_point_satisfies_parsed_requires 0
  rw [gAdmDefs_is_gDefs, gAdmTopReq_is_gTopReq] at h
  exact trow_requires ▸ h

section point
variable (u : String → Nat) (hu : ∀ s, pctx.lookupVar s = (u s : ℂ))
include hu

/-- the point's values, read through any value function the point's context realises -/
theorem value_eq (name : String) (n : Nat) (h : pctx.lookupVar name = ((n : Nat) : ℂ)) :
    u name = n := by
  exact_mod_cast (hu name).symm.trans h

/-- the point's deviation budget and mask: `accDelta u = 168516`, `maskBits = 28` -/
theorem paper_point_budget : accDelta u = 168516 ∧ u "maskBits" = 28 := by
  refine ⟨?_, value_eq u hu "maskBits" 28 pv_maskBits⟩
  unfold accDelta
  rw [value_eq u hu "P" 21696 pv_P, value_eq u hu "W4" 5 pv_W4,
    value_eq u hu "trunc" 4753864465 pv_trunc, value_eq u hu "f" 33 pv_f, devDelta_paper_point]

/-- **T5 at the RSA-2048 paper point, with no hypothesis left.** The masked state the
program holds after the approximate modexp is within squared distance `2 · 168516 / 2^28` of the
ideal masked state. -/
theorem paper_point_masked_distance :
    wordDist u (eA TR u) (eI u) ≤ 2 * (168516 : ℝ) / (2 : ℝ) ^ 28 := by
  have h := wordDist_eA_eI_le_of_top (0 + 44000) pctx TR u hu tables_at paper_point_requires
    (by rw [value_eq u hu "P" 21696 pv_P, value_eq u hu "W1" 214 pv_W1,
      value_eq u hu "w1" 6 pv_w1]; norm_num)
  obtain ⟨hδ, hmb⟩ := paper_point_budget u hu
  rw [hδ, hmb] at h
  exact_mod_cast h

/-- **T5 and T6 at the RSA-2048 paper point, with no hypothesis left.** The root of the
program's good-outcome mass is at least the root of the ideal word's mass under the program's
readout, less `√(2 · 168516 / 2^28)`. -/
theorem paper_point_sqrt_progMass :
    Real.sqrt (wordMass u (eI u)) - Real.sqrt (2 * (168516 : ℝ) / (2 : ℝ) ^ 28) ≤
      Real.sqrt (progMass TR u) := by
  have hrb : pctx.recBase = u "top" := by
    rw [value_eq u hu "top" 1695 pv_top]; exact pctx_rbase
  have h := sqrt_progMass_ge_of_top (0 + 44000) pctx TR u hu hrb tables_at
    paper_point_requires
    (by rw [value_eq u hu "P" 21696 pv_P, value_eq u hu "W1" 214 pv_W1,
      value_eq u hu "w1" 6 pv_w1]; norm_num)
  obtain ⟨hδ, hmb⟩ := paper_point_budget u hu
  rw [hδ, hmb] at h
  exact_mod_cast h

end point

/-- the loss at the point is at most `0.0355` in amplitude -/
theorem paper_point_sqrt_loss :
    Real.sqrt (2 * (168516 : ℝ) / (2 : ℝ) ^ 28) ≤ 71 / 2000 := by
  rw [Real.sqrt_le_iff]
  norm_num

#verify_clean paper_point_budget
#verify_clean paper_point_masked_distance
#verify_clean paper_point_sqrt_progMass
#verify_clean paper_point_sqrt_loss

end FormalRV.Audit.Gidney2025.PaperPointMaskedState
