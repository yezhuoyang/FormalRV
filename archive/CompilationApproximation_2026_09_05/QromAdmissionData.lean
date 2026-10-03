import FormalRV.QParamSpecPPM.ClosedCompilationReflection

/-! Reuse the syntax cache for a literal non-base invocation. Every reflected result is
checked against the actual passes in QromAdmissionInstance before it supplies evidence. -/

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionData

closed_compilation_data literal from "FormalRV/Examples/Lookup/Lookup.prog"
  to "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMSegCoh"
  with_args [1,1,0,1,2,1,1,0,3,0,0,4] scope_fuel 512

/-- error: closed_compilation_data: argument count does not match the saved declarations -/
#guard_msgs in
closed_compilation_data wrongArity from "FormalRV/Examples/Lookup/Lookup.prog"
  to "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMSegCoh"
  with_args [1] scope_fuel 512

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionData
