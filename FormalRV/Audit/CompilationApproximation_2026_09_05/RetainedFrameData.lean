import FormalRV.QParamSpecPPM.ProductionReflection

/-! Saved reset and correction gadgets, parsed independently of producer proofs. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames

production_unit primer from "FormalRV/Examples/Primer/primer.prog"
  to "FormalRV/Examples/Primer/primer.qppm" for "mz"
production_unit shor from "FormalRV/Examples/Shor/Shor.prog"
  to "FormalRV/Examples/Shor/Shor.qppm" for "measurePhase"
production_unit gidney from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mzDescending"
production_unit vent from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "ventCorrectAt"

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames
