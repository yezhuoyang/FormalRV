import FormalRV.Compile.Code.CodeSelection

/-!
# Code registry entries checked against the compiler's code selection

This module pins the code registry: the definitions `registry_0` to `registry_5` are the `CodeBlock`s
that the compiler's `CodeSelection.registry` returns for one code name and distance each (Surface at
distances 1, 3 and 5, Steane, LP2 and FiveQubit), and `registry_0_checked` to `registry_5_checked` prove
those equalities in the kernel. The file is exported by `compiler/test/code_selection.ml`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace FormalRV.CodeRegistryAudit

def registry_0 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }

theorem registry_0_checked : FormalRV.Compile.CodeSelection.registry "surface" 1 = some registry_0 := by
  decide +kernel

#verify_clean registry_0_checked

def registry_1 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }

theorem registry_1_checked : FormalRV.Compile.CodeSelection.registry "surface" 3 = some registry_1 := by
  decide +kernel

#verify_clean registry_1_checked

def registry_2 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "Surface", n := 25, k := 1, d := 5, stabs := [(.uniform .x [1, 2]), (.uniform .x [3, 4]), (.uniform .x [0, 1, 5, 6]), (.uniform .x [2, 3, 7, 8]), (.uniform .x [6, 7, 11, 12]), (.uniform .x [8, 9, 13, 14]), (.uniform .x [10, 11, 15, 16]), (.uniform .x [12, 13, 17, 18]), (.uniform .x [16, 17, 21, 22]), (.uniform .x [18, 19, 23, 24]), (.uniform .x [20, 21]), (.uniform .x [22, 23]), (.uniform .z [0, 5]), (.uniform .z [1, 2, 6, 7]), (.uniform .z [3, 4, 8, 9]), (.uniform .z [5, 6, 10, 11]), (.uniform .z [7, 8, 12, 13]), (.uniform .z [9, 14]), (.uniform .z [10, 15]), (.uniform .z [11, 12, 16, 17]), (.uniform .z [13, 14, 18, 19]), (.uniform .z [15, 16, 20, 21]), (.uniform .z [17, 18, 22, 23]), (.uniform .z [19, 24])], logX := [(.uniform .x [0, 5, 10, 15, 20])], logZ := [(.uniform .z [0, 1, 2, 3, 4])] }

theorem registry_2_checked : FormalRV.Compile.CodeSelection.registry "surface" 5 = some registry_2 := by
  decide +kernel

#verify_clean registry_2_checked

def registry_3 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }

theorem registry_3_checked : FormalRV.Compile.CodeSelection.registry "steane" 3 = some registry_3 := by
  decide +kernel

#verify_clean registry_3_checked

def registry_4 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }

theorem registry_4_checked : FormalRV.Compile.CodeSelection.registry "lp2" 2 = some registry_4 := by
  decide +kernel

#verify_clean registry_4_checked

def registry_5 : FormalRV.QParamQEC.Syntax.CodeBlock := { name := "FiveQubit", n := 5, k := 1, d := 3, stabs := [{ negative := false, sites := [(0, .x), (1, .z), (2, .z), (3, .x)] }, { negative := false, sites := [(1, .x), (2, .z), (3, .z), (4, .x)] }, { negative := false, sites := [(0, .x), (2, .x), (3, .z), (4, .z)] }, { negative := false, sites := [(0, .z), (1, .x), (3, .x), (4, .z)] }], logX := [(.uniform .x [0, 1, 2, 3, 4])], logZ := [(.uniform .z [0, 1, 2, 3, 4])] }

theorem registry_5_checked : FormalRV.Compile.CodeSelection.registry "fivequbit" 3 = some registry_5 := by
  decide +kernel

#verify_clean registry_5_checked

end FormalRV.CodeRegistryAudit
