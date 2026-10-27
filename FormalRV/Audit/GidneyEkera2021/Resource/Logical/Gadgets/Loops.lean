import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceSpec
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulFromLow
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.IdealIQFT

/-!
# GidneyEkera2021 resource proof: the Σ columns

The resource columns whose cost is a sum, each the elaborated call welded to the gadget's parsed
`resource` line: `mulInPlaceConst`, the first popcount `Σ` and the first six-level call descent;
`unaryQROMSegCoh`, the first recursive column; `mulFromLowConst`, the narrow-loop family; and
`cosetPrepFromZero`, which calls it; and `gIdealIQFT`, two nested varying-cell loops and the first
`rot` column. The `cosetPrepFromZero` column first stated against `mulInPlaceConst` is retracted
in place, its declarations commented out, because the gadget now calls `mulFromLowConst`; it is
re-closed against the current artifact.

The parts, in order: `MulInPlaceCircuit`, `MulInPlaceSpec`, `QromSegCoh`, `MulFromLow`,
`IdealIQFT`.
-/
