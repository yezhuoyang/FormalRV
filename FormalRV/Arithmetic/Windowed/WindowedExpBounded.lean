/-
  FormalRV.Shor.WindowedCircuit — WindowedExpBounded: the BOUNDEDNESS/LOCALITY foundation for a FRAMED
  correctness theorem of the selected windowed modexp gate (so a second live exponent register outside the
  footprint is preserved).  Boundedness first (weaker than full `Gate.WellTyped`), reusing the existing
  measured-adder `Gate.boundedBy` locality lemmas + the `maxIdx_*` width bounds.

  Reuse:
    • `MeasuredAdder.Gate.boundedBy` / `Gate.applyNat_congr_lt` (locality below `B`).
    • `GidneySubtractFixup.Gate_boundedBy_preserves_ge` (frame: indices `≥ B` preserved).
    • `WindowedWidth.maxIdx_*` (+ `maxIdx_foldl_seq_le`) and `WindowedWidthAudit.maxIdx_accYSwap_cuccaro_le`.

  This file adds the two generic bridges the framed theorem needs:
    • `boundedBy_of_maxIdx_lt` — `maxIdx g < B → Gate.boundedBy B g` (so the existing `maxIdx_*` bounds
      produce `Gate.boundedBy` with no structural re-proof).
    • `maxIdx_copyWindowAt_le` — the tiny `copyWindowAt` width wrapper (the exp-window copy uses an address
      OFFSET `aOff`, unlike `copyWindow`).

  Kernel-clean: no sorry / new axioms / native_decide.  (This is `Gate.applyNat`-level boundedness, not yet a
  `uc_eval`/`WellTyped` superposition lift.)
-/
import FormalRV.Arithmetic.Windowed.WindowedWidth
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Arithmetic.MeasuredAdder (Gate.boundedBy)
open FormalRV.Shor.WindowedWidth (maxIdx_foldl_seq_le)

/-- **`maxIdx` bounds `Gate.boundedBy`.**  If the largest referenced index is `< B`, the gate only touches
    indices `< B`.  Lets the existing `maxIdx_*` width lemmas yield `Gate.boundedBy` for free. -/
theorem boundedBy_of_maxIdx_lt : ∀ (g : Gate) (B : Nat), maxIdx g < B → Gate.boundedBy B g := by
  intro g
  induction g with
  | I => intro B _; trivial
  | X q => intro B h; exact h
  | CX c t =>
      intro B h
      exact ⟨lt_of_le_of_lt (le_max_left c t) h, lt_of_le_of_lt (le_max_right c t) h⟩
  | CCX a b c =>
      intro B h
      exact ⟨lt_of_le_of_lt (le_max_left a _) h,
        lt_of_le_of_lt (le_trans (le_max_left b c) (le_max_right a _)) h,
        lt_of_le_of_lt (le_trans (le_max_right b c) (le_max_right a _)) h⟩
  | seq g₁ g₂ ih₁ ih₂ =>
      intro B h
      exact ⟨ih₁ B (lt_of_le_of_lt (le_max_left _ _) h), ih₂ B (lt_of_le_of_lt (le_max_right _ _) h)⟩

/-- **`copyWindowAt` width.**  The exp-window copy `copyWindowAt w srcBase j aOff` (CX from source
    `srcBase + j·w + i` to address `1 + 2·(aOff+i)`, `i < w`) touches no index above `B`, given the source
    top `srcBase + j·w + w ≤ B` and the address top `1 + 2·(aOff+w) ≤ B`. -/
theorem maxIdx_copyWindowAt_le (w srcBase j aOff B : Nat)
    (hsrc : srcBase + j * w + w ≤ B) (haddr : 1 + 2 * (aOff + w) ≤ B) :
    maxIdx (copyWindowAt w srcBase j aOff) ≤ B := by
  unfold copyWindowAt
  apply maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx])
  intro i hi
  rw [List.mem_range] at hi
  simp only [maxIdx, ulookup_address_idx]
  omega

#verify_clean FormalRV.Shor.WindowedCircuit.boundedBy_of_maxIdx_lt
#verify_clean FormalRV.Shor.WindowedCircuit.maxIdx_copyWindowAt_le

end FormalRV.Shor.WindowedCircuit
