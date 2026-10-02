import FormalRV.QParamQEC.Syntax

namespace FormalRV.Examples.ScheduledExtraction.lp2
def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }
end FormalRV.Examples.ScheduledExtraction.lp2
