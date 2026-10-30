import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Loops.QromSegCoh
import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# GidneyEkera2021 resource proof: `mulFromLowConst` and `cosetPrepFromZero`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulFromLow` that read no
program: `mulFromLowCliffN`, `cosetPrepLowCost`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulFromLow` keeps the rows that read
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

/-! ### §16c The cost witnesses

SPELLED TO MATCH THE `define` CHAIN'S EVALUATION ORDER, as §14c's note demands: `toff` is
`low * (2 * bits) + bits * (2 * bits)` and NOT `(low + bits) * 2 * bits`. -/

/-- the `low`-wide twin of `mulAccCliffN`.  Note the `bits` in `popcN _ bits` does NOT narrow —
only the RANGE does; that is exactly what `cliffMulAccConstLow`'s `Σ i < low` says. -/
def mulAccLowCliffN (bits cst low : Nat) : Nat :=
  ∑ i ∈ Finset.range low,
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulFromLowCliffN (bits cst cstInv low : Nat) : Nat :=
  mulAccLowCliffN bits cst low + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

/-! ## §17 `cosetPrepFromZero` — the column against the artifact

`cosetPrepFromZero` calls `mulFromLowConst`, not `mulInPlaceConst` (§14j).  §16 supplies the four
`define` values and the two pricing lemmas the column needs, so it is stated here about the
circuit the artifact contains.  In the `resource` line `toffCosetPrep` takes `(bits, cm)` and
`cliffCosetPrep` delegates to `cliffMulFromLow`; both lookups below are `rfl` against the parse. -/

/-- SPELLED IN THE `define` CHAIN'S ORDER: `toffCosetPrep(bits, cm) = toffMulFromLow(bits, cm)
    + toffRelocAdder(bits)`, i.e. `(cm·(2·bits) + bits·(2·bits)) + 2·bits`. -/
def cosetPrepLowCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits),
    toff := cm * (2 * bits) + bits * (2 * bits) + 2 * bits,
    cliff := cm + mulFromLowCliffN bits nn ninv cm
             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kk bits + 4 * bits) }

end FormalRV.Audit.GidneyEkera2021.ResourceProof
