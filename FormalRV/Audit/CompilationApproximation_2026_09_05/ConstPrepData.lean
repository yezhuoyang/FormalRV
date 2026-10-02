import FormalRV.QParamSpecPPM.ProductionReflection

/-! Parsed source/target data, independent of the compilation producer. Keeping reflection
in this module lets compiler-proof edits reuse these checked, cached input declarations. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus

production_unit cain from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  to "FormalRV/Audit/CainXu2026/CainXu2026.qppm" for "cPrepConst"
production_unit ekera from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" for "cPrepConst"
production_unit gidney from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "prepConst"
production_unit shor from "FormalRV/Examples/Shor/Shor.prog"
  to "FormalRV/Examples/Shor/Shor.qppm" for "prepConst"

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus
