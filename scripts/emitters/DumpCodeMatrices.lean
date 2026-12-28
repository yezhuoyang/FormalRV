/-
Print the check matrices of four CSS codes for the search for logical operators.

For each of the codes `lpTiny`, `bbSmall`, `lp16` and `lp20` the program prints a line `CODE name n`
and the matrices as the lines `HX …` and `HZ …`. `scripts/validation/find_logicals.py` reads this
output and searches for logical bases outside Lean. A basis that it finds is checked in Lean with
`LogicalBasis.valid`. This program checks nothing.

Run: lake env lean --run scripts/emitters/DumpCodeMatrices.lean > code_matrices.txt
-/
import FormalRV.QEC.Instances
import FormalRV.QEC.LogicalFinder

open FormalRV.QEC FormalRV.QEC.Instances FormalRV.QEC.Algebraic
open FormalRV.QEC.LogicalFinder

def dumpCode (name : String) (c : CSSCode) : IO Unit := do
  IO.println s!"CODE {name} {c.n}"
  IO.println s!"HX {repr c.hx}"
  IO.println s!"HZ {repr c.hz}"

def main : IO Unit := do
  dumpCode "lpTiny" lpTiny
  dumpCode "bbSmall" bbSmall
  -- The two larger codes print large matrices.
  dumpCode "lp16" lp16
  dumpCode "lp20" lp20
