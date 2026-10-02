import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.SignedExtraction.yy_negative
def code : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "YYNegative", n := 2, k := 1, d := 1
    stabs := [
      { negative := true, sites := [(0, .y), (1, .y)] }]
    logX := [
      (.uniform .x [0, 1])]
    logZ := [
      { negative := false, sites := [(0, .x), (1, .z)] }] }
end FormalRV.Examples.SignedExtraction.yy_negative
