import FormalRV.QParamSpec.Basis.Rail.BasisRule
import FormalRV.QParamSpec.Basis.Rail.NatValues
import FormalRV.QParamSpec.Basis.Rail.SumAndProduct
import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Basis.Rail.GateLayer
import FormalRV.QParamSpec.Basis.Rail.CompositionAndPhase

/-!
# The canonical proof path for basis rows

This module is the proof path from a parsed program to its meaning, `Circ` through `elabAt` and
`Circ.toBaseCom` to `c_eval`, written once for rows whose specification is a basis function. It
proves the basis-action rule for gates (`c_eval_x_pure`, `c_eval_cx_pure`, `c_eval_ccx_pure`), the
driver `specTriple_of_basis_relabel`, and the loop rule `c_eval_loop_basis` by which a `for` loop is
a fold. It also develops the value calculus the rows read: band writes and strided bands, `flip` as
XOR (`flip_eq_xor`), and the natural-number values of spec expressions (`evalF_add_nat`,
`evalF_mul_nat`, `valN_sub`, `valN_pow`).

`BasisRule` holds the rule, the gate instances, the driver, the loop rule and `flip` as XOR.
`NatValues` holds the natural-number value calculus and the bit-level `define`s. `SumAndProduct`
holds the `Σ` and `Π` arms and the binary-weight identities. `BandsAndLoops` reads contiguous and
strided bands and lowers loops. `GateLayer` reuses the `Gate`-level arithmetic.
`CompositionAndPhase` holds the composition rule, the swap fold and the phase driver.
-/
