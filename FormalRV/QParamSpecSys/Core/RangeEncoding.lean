import FormalRV.QParamSpecSys.Core.Spec
import FormalRV.Verifier.ProofGate

/-!
# Printing counted spans as inclusive ranges

This module gives the shared arithmetic for printing a counted span as inclusive endpoints: `width` and
`keys`. Natural subtraction requires shifting the lower endpoint for empty spans; otherwise base zero
invents one element.
-/

namespace FormalRV.QParamSpecSys.RangeEncoding

theorem width (base count : Nat) :
    (base + count - 1 + 1) - (base + (1 - count)) = count := by omega

/-- The inclusive representation preserves every address, including an empty source span. -/
theorem keys {α : Type*} (reg : α) (base count : Nat) :
    (List.range ((base + count - 1 + 1) - (base + (1 - count)))).map
        (fun i ↦ (reg, base + (1 - count) + i)) =
      (List.range count).map (fun i ↦ (reg, base + i)) := by
  rw [width]
  by_cases empty : count = 0
  · simp [empty]
  · have lower : 1 - count = 0 := by omega
    simp [lower]

#verify_clean width
#verify_clean keys

end FormalRV.QParamSpecSys.RangeEncoding
