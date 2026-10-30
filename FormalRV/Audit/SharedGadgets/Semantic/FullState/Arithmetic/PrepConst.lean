import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Full-state rows of the constant-prep leaves `cPrepConst` and `cPrepMasked`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.PrepConst` that read no
program: `cpcBinds`, `bitN_mul_bit`, `cpmBinds`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.PrepConst` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The constant-prep leaves under full-state rows

`cPrepConst` xors a constant into a register; `cPrepMasked` xors it under a control bit. Both are
leaves: their proofs read their own gates. Each exports its parsed call and its row's action. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)

theorem xor_pow_lt {dim w p : Nat} (hw : w < 2 ^ dim) (hp : p < dim) : w ^^^ 2 ^ p < 2 ^ dim :=
  Nat.xor_lt_two_pow hw (Nat.pow_lt_pow_right (by decide) hp)

/-! ### `cPrepConst` -/

abbrev cpcBinds (dim addBase cst n : Nat) : List (String × Nat) :=
  [("dim", dim), ("addBase", addBase), ("cst", cst), ("n", n)]

/-! ### `cPrepMasked` -/

theorem bitN_mul_bit (z c v j : Nat) : (bitN z c * v).testBit j = (v.testBit j && z.testBit c) := by
  unfold bitN; cases z.testBit c <;> simp

abbrev cpmBinds (dim ctrl addBase cst n : Nat) : List (String × Nat) :=
  [("dim", dim), ("ctrlIdx", ctrl), ("addBase", addBase), ("cst", cst), ("n", n)]

end GEFullStatePilot
