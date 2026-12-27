import FormalRV.QParamQEC.Syntax

/-!
# Code block of the compiled maintenance example

Generated from the exact code declaration supplied by this QEC input.
-/

namespace FormalRV.Examples.CompiledMaintenance
def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "FourTwoTwo", n := 4, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .z [0, 1, 2, 3])], logX := [(.uniform .x [0, 1]), (.uniform .x [0, 2])], logZ := [(.uniform .z [0, 2]), (.uniform .z [0, 1])] }
end FormalRV.Examples.CompiledMaintenance
