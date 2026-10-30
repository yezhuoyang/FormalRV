import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# GidneyEkera2021 resource proof: `mulInPlaceConst`, the circuit half: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit` that
read no program: `mulAccCliffN`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit` keeps the rows that read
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

/-! ### §14c The cost witnesses — read off the frozen leaf costs, and spelled to match the spec

THE SPELLING IS LOAD-BEARING, and §11f already paid for learning it: `toff` is written
`2 * (bits * (2 * bits))` and NOT `4 * bits^2` because that is the ORDER the `define` chain
`toffMulInPlace → toffMulAccConst → toffRelocAdder` evaluates in. -/

/-- **THE NON-CONSTANT CELL, AS A ℕ.**  Trip `i` prepares `(cst·2^i) mod 2^bits`, so the
    Clifford count of `mulAccConst` is a Σ over a popcount whose ARGUMENT moves with the index.
    This is exactly the `.prog`'s `cliffMulAccConst`, spelled in ℕ. -/
def mulAccCliffN (bits cst : Nat) : Nat :=
  ∑ i ∈ Finset.range bits,
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

end FormalRV.Audit.GidneyEkera2021.ResourceProof
