import FormalRV.Compile.Extraction.ScheduledExtraction
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.Examples.ScheduledExtraction.lp2Source
import FormalRV.Examples.ScheduledExtraction.steaneSource

namespace FormalRV.Examples.ScheduledExtraction
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Circuit
open FormalRV.Compile.SystemExtraction
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace lp2
def code : FormalRV.QEC.CSSCode where
  n := sourceCode.n
  hx := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .x)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains
  hz := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .z)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains

theorem source_valid : FormalRV.Compile.CodeInterpretation.checkCode sourceCode = true := by
  decide +kernel

theorem source_stabilizers :
    (FormalRV.Compile.CodeInterpretation.interpretCode sourceCode).map (fun c ↦ c.checks) =
      some code.toStabilizers := by decide +kernel

#verify_clean source_valid
#verify_clean source_stabilizers
end lp2

namespace steane
def code : FormalRV.QEC.CSSCode where
  n := sourceCode.n
  hx := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .x)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains
  hz := (sourceCode.stabs.filter (fun row ↦ row.uniformKind == some .z)).map fun row ↦
    (List.range sourceCode.n).map row.support.contains

theorem source_valid : FormalRV.Compile.CodeInterpretation.checkCode sourceCode = true := by
  decide +kernel

theorem source_stabilizers :
    (FormalRV.Compile.CodeInterpretation.interpretCode sourceCode).map (fun c ↦ c.checks) =
      some code.toStabilizers := by decide +kernel

#verify_clean source_valid
#verify_clean source_stabilizers
end steane

end FormalRV.Examples.ScheduledExtraction
