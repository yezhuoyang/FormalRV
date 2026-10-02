import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.SignedExtraction.yy
def code : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "YY", n := 2, k := 1, d := 1
    stabs := [
      (.uniform .y [0, 1])]
    logX := [
      (.uniform .x [0, 1])]
    logZ := [
      { negative := false, sites := [(0, .x), (1, .z)] }] }
end FormalRV.Examples.SignedExtraction.yy
