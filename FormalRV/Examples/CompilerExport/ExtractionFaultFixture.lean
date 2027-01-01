import FormalRV.QEC.Circuit.PhysCircuit
import FormalRV.QParamQEC.Syntax

/-!
# The Steane code and one extraction round

Written by the compiler: the code `Code.steane` and one round of its checks.
-/

namespace FormalRV.CompilerExportTests.ExtractionFaultFixture
def code : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "Steane", n := 7, k := 1, d := 3,
    stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]),
    (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])],
    logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }
def round : FormalRV.QEC.Circuit.PhysCircuit :=
  [(.prep .x 7), (.cx 7 3), (.cx 7 4), (.cx 7 5), (.cx 7 6), (.meas .x 7), (.prep .x 8), (.cx 8 1),
    (.cx 8 2), (.cx 8 5), (.cx 8 6), (.meas .x 8), (.prep .x 9), (.cx 9 0), (.cx 9 2), (.cx 9 4),
    (.cx 9 6), (.meas .x 9), (.prep .z 10), (.cx 3 10), (.cx 4 10), (.cx 5 10), (.cx 6 10),
    (.meas .z 10), (.prep .z 11), (.cx 1 11), (.cx 2 11), (.cx 5 11), (.cx 6 11), (.meas .z 11),
    (.prep .z 12), (.cx 0 12), (.cx 2 12), (.cx 4 12), (.cx 6 12), (.meas .z 12)]
end FormalRV.CompilerExportTests.ExtractionFaultFixture
