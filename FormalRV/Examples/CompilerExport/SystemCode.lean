import FormalRV.QParamQEC.Syntax

/-! Generated with the actual R2 system fixture by compiler/test/resource_lifetimes.ml.
The existing OCaml AST exporter serializes the same source code declaration used for extraction.
The exporter and its association with the generated system text remain a trusted boundary. -/

namespace FormalRV.Examples.CompilerExport.SystemCode

def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "Surface", n := 9, k := 1, d := 3, stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [1, 2]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 3, 4]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [4, 5, 7, 8]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [6, 7]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 3]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [1, 2, 4, 5]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [3, 4, 6, 7]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [5, 8])], logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 3, 6])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1, 2])] }

end FormalRV.Examples.CompilerExport.SystemCode
