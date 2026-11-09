import FormalRV.Audit.Beverland2022.Semantic.Readout.Cycle
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Loop

/-!
# Beverland 2022's recycled window is the shared window loop's

Zhou2025 and Jacinto2026 reach the final branch family through the shared recycled-window loop
(`Shared.Semiclassical.qpeLoop`, `qpe_loop`). Beverland's parsed cycle (`beverland_cycle_channel`) is
the same loop body: `bvWindowCom` is `qpeRead` at the cycle's record base, and the window width
`min 5 (nA + ehL − 5m)` is `qpeW 5 (nA + ehL) m`. So the cycle Beverland's source runs at window `m`
is window `m` of `qpeLoop` with `wE = 5`, `nE = nA + ehL`, the exponent wires at `expWire` and the
records at `cb + readBase` (`bv_cycle_is_qpe_window`).

This is the loop body of the outer induction `SourceSuccess` assumes as `hfam`. The induction itself,
from the parsed `forRange` over windows to `qpeLoop`, the prefix (`cosetPrepFromZero` twice and the
control flip) to the branch family `qpe_loop` starts from, and the multiplication's `MargAction` in the
form `qpe_loop` reads, are not proved here.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAsc
open FormalRV.Audit.Shared.Semiclassical (qpeRead qpeAngle qpeW rotCells stageCell windowCells
  qpeLoop_succ)

/-- **The feedback cell is the shared rotation cell**, its wires the records below `R + j`. -/
theorem bv_feedback_eq_rotCells (dim q R j u : Nat) :
    bvFeedbackCom dim q R j u = rotCells dim q u (fun t ↦ R + j - (1 + t)) qpeAngle := by
  unfold bvFeedbackCom rotCells qpeAngle
  rw [ascCom_eq_foldl]

/-- **Beverland's readout window is the shared `qpeRead`** at record base `R` and position `j`. -/
theorem bvWindowCom_eq_qpeRead (dim eb R j nA n : Nat) :
    bvWindowCom dim eb R j nA n = qpeRead dim eb R nA j n := by
  unfold bvWindowCom qpeRead windowCells
  rw [ascCom_eq_foldl]
  congr 1
  funext acc i
  unfold stageCell
  rw [bv_feedback_eq_rotCells]
  simp only [Nat.add_assoc]

/-- The window width of Beverland's cycle is the shared loop's. -/
theorem bv_window_width (nE m : Nat) : min 5 (nE - m * 5) = qpeW 5 nE m := by
  unfold qpeW
  rw [Nat.mul_comm m 5]
  split_ifs <;> omega

/-- **Beverland's cycle at window `m` is window `m` of the shared loop**: the Hadamards on the
window, the multiplication `CM`, and the readout, with `wE = 5`, `nE = nA + ehL`. -/
theorem bv_cycle_is_qpe_window (dim eb R nA ell m : Nat) (CM : BaseCom dim) :
    Com.useq (FormalRV.QParam.Ex1.hBandCom dim eb (min 5 (nA + ell - m * 5)))
        (Com.useq CM (bvWindowCom dim eb R (m * 5) nA (min 5 (nA + ell - m * 5)))) =
      Com.useq (FormalRV.QParam.Ex1.hBandCom dim eb (qpeW 5 (nA + ell) m))
        (Com.useq CM (qpeRead dim eb R nA (m * 5) (qpeW 5 (nA + ell) m))) := by
  rw [bvWindowCom_eq_qpeRead, bv_window_width]

#verify_clean bv_feedback_eq_rotCells
#verify_clean bvWindowCom_eq_qpeRead
#verify_clean bv_window_width
#verify_clean bv_cycle_is_qpe_window

end FormalRV.Audit.Beverland2022.Semantic
