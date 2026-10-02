import FormalRV.QParamSpecPPM.ProductionReflection

/-! Parsed corpus inputs shared independently of the sequence-regrouping proof library. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductGrouping

production_unit cain from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  to "FormalRV/Audit/CainXu2026/CainXu2026.qppm" for "powerProduct"
production_unit ekera from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" for "powerProduct"
production_unit gidney from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "powerProduct"

end FormalRV.Audit.CompilationApproximation_2026_09_05.PowerProductGrouping
