import FormalRV.QParamQEC.Syntax

/-!
# Two-qubit YY code of the signed-extraction example

This module holds, as data, the `code` of the `yy` signed-extraction example: a two-qubit code with
the single stabilizer YY, exported by `compiler/test/signed_extraction.ml`.
-/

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
