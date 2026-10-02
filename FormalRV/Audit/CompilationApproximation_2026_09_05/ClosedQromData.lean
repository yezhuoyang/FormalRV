import FormalRV.QParamSpecPPM.ProductionReflection
import FormalRV.QParamSpecPPM.ClosedCompilationReflection

/-! Actual saved recursive QROM source and target, reflected independently. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData

production_unit lookup from "FormalRV/Examples/Lookup/Lookup.prog"
  to "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMSegCoh"

closed_compilation_data cached from "FormalRV/Examples/Lookup/Lookup.prog"
  to "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMSegCoh" at_depth 1 scope_fuel 512

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData
