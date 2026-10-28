import FormalRV.QParamQEC.Syntax

/-!
# Five-qubit code of the signed-extraction example

This module holds, as data, the `code` of the `five` signed-extraction example: the five-qubit
`[[5,1,3]]` code with all stabilizer signs positive, exported by `compiler/test/signed_extraction.ml`.
-/

namespace FormalRV.Examples.SignedExtraction.five
def code : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "FiveQubit", n := 5, k := 1, d := 3
    stabs := [
      { negative := false, sites := [(0, .x), (1, .z), (2, .z), (3, .x)] },
      { negative := false, sites := [(1, .x), (2, .z), (3, .z), (4, .x)] },
      { negative := false, sites := [(0, .x), (2, .x), (3, .z), (4, .z)] },
      { negative := false, sites := [(0, .z), (1, .x), (3, .x), (4, .z)] }]
    logX := [
      (.uniform .x [0, 1, 2, 3, 4])]
    logZ := [
      (.uniform .z [0, 1, 2, 3, 4])] }
end FormalRV.Examples.SignedExtraction.five
