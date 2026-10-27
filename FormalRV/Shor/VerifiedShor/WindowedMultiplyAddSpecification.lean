import FormalRV.Shor.VerifiedShor.WindowedMultiplyAddSpecification.ReusableGuardAndCase1Unified
import FormalRV.Shor.VerifiedShor.WindowedMultiplyAddSpecification.Case2NoOpReusable
import FormalRV.Shor.VerifiedShor.WindowedMultiplyAddSpecification.Case3NoOpAndComposedCorrect
import FormalRV.Shor.VerifiedShor.WindowedMultiplyAddSpecification.MultiWindowSpecScaffold

/-!
# Unified state equalities and the spec of the window-2 selected add

This module imports the parts that complete the window-size-2 selected add:
`ReusableGuardAndCase1Unified` (reusable no-op helpers and the unified case-1 state equality),
`Case2NoOpReusable` (case-2 no-ops and unified state equality), `Case3NoOpAndComposedCorrect`
(case-3 no-ops, composed correctness and the spec wrapper) and `MultiWindowSpecScaffold` (the
iterated spec, full-state spec and multi-window input encoding). All parts share the namespace
`FormalRV.Shor.VerifiedShor.Windowed`, so importers get every declaration from this one module.
-/
