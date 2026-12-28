import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# GidneyEkera2021 resource proof: `unaryQROMSegCoh`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh` that
read no program: `popW`, `qromLeafSum`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh` keeps the rows that read
`GE2021.prog`.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §15 The leaf sum of `unaryQROMSegCoh`

The recursion tree has `2^d − 1` internal nodes, each `CCX ; CX ; CX ; H ; measure ; when(H;CX;H;X)`
= `{ toff := 1, t := 7, cliff := 7, meas := 1 }`, and `2^d` leaves. The leaf at recursion base `b`
runs `for j < W: if bit(T[tOff+b], W−1−j) then CX`, so it costs the popcount of the low `W` bits of
`T[tOff+b]`. The recursion visits bases `b` and `b + 2^(d−1)`, so the leaf bases are
`base .. base + 2^d − 1` and the total over the leaves is `Σ_{a<2^d} popcount_W (T[tOff+base+a])`,
the `Σ` of the `.prog`'s `cliffQROM`. The column is proved in
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh`. -/

/-- popcount of the low `W` bits — what one QROM leaf emits, one `CX` per set bit. -/
def popW (Wv x : Nat) : Nat := ∑ j ∈ Finset.range Wv, (if x.testBit j then 1 else 0)

/-- the tree's leaf contribution: the `.prog`'s `Σ a < 2^d . Σ j < W . bit(T[tOff+base+a], j)`. -/
def qromLeafSum (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Nat :=
  ∑ a ∈ Finset.range (2 ^ dv), popW Wv (tb (tOff + base + a))

end FormalRV.Audit.GidneyEkera2021.ResourceProof
