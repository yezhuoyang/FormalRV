import FormalRV.QParamSpecPPM.ProductionReflection

/-! The actual Cain/Xu measurement/copy/reset artifact, parsed separately from the producer. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout

production_unit cain from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  to "FormalRV/Audit/CainXu2026/CainXu2026.qppm" for "cxExpMeasure"

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout
