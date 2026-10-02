import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorArithmeticUnitBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError
import FormalRV.QParamSpecPPM.CitedContractiveRun
import FormalRV.QParamSpecPPM.CitedContractiveMeasurement
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorReadoutUnitBounds

/-! Regression target for unit bounds in Shor's retained arithmetic and its measurement
building blocks. The inverse-QFT summary retains its proved nonzero approximation error.
This target does not assert that the complete Shor program has been assembled. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError

open FormalRV.QParamSpecPPM.ScopedProductionCore

theorem full_bounds (dim D R M n base : Nat) :
    (ShorQftClosure.generated dim D R M).draft.bounds (ShorLocalCallees.parameters n base) =
      ⟨phaseError n, 1, 1, 1⟩ := by
  rw [bounds_shape]
  simp [Bounds.loop_unit, Bounds.seq, Bounds.exact, phaseError]

#verify_clean full_bounds

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError
