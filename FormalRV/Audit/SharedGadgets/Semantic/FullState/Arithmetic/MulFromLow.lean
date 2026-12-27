import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Adders.RelocMajRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.Cascade

/-!
# Full-state row of `mulFromLowConst` from its callees' rows: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulFromLow` that read no
program: `mflBinds`, `MflGeom`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulFromLow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `mulFromLowConst` from its three callees' rows only

`x = getReg(z, regBase, low)`. The low multiply-accumulate writes `cst*x` into the cleared
accumulator, the swap exchanges the two registers, and the second multiply-accumulate by
`-cstInv` clears the accumulator again. The composite is register arithmetic plus one modular
fact, `inv_cancel`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

/-! ### Words -/

/-- the admitted input: the register holds its low part, accumulator and work band clear -/
def mulPrepN (bits low reg acc add z : Nat) : Nat :=
  setRegN (setRegN (setRegN z reg bits (getRegN z reg low)) acc bits 0) add (bits + 1) 0

theorem getRegN_setRegN_prefix {z b n v m : Nat} (hm : m ≤ n) :
    getRegN (setRegN z b n v) b m = v % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow]
  by_cases hj : j < m
  · rw [ite_eq_left (show b ≤ b + j ∧ b + j < b + n by omega), Nat.add_sub_cancel_left]
  · simp [hj]

/-! ### The row -/

abbrev mflBinds (dim bits low cst cstInv reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("low", low), ("cst", cst), ("cstInv", cstInv),
    ("regBase", reg), ("accBase", acc), ("addBase", add)]

structure MflGeom (dim bits low cst cstInv reg acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hlow0 : 0 < low
  hlow : low ≤ bits
  hinv : cst * cstInv % 2 ^ bits = 1
  hci : cstInv < 2 ^ bits
  hcst : cst < 2 ^ bits
  hra : reg + bits ≤ acc

end GEFullStatePilot
