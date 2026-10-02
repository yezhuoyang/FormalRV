import FormalRV.QParamQEC.Syntax

namespace FormalRV.Examples.ScheduledExtraction.steane
def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }
end FormalRV.Examples.ScheduledExtraction.steane
