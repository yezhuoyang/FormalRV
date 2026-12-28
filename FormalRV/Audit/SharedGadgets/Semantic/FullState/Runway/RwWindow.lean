import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwVirtual
import FormalRV.QParamSpec.Basis.Rail.NatValues

/-!
# A window of the folded register is the source define's window: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwWindow` that read no
program: `bitN_congr`. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwWindow` keeps the
rest.
-/

set_option autoImplicit false

/-! ## A window read from the folded register is the source define's window

`geCopyFoldedWindow` reads window `k` of the folded register at `R` in the full state; the source
define `rwPassSum` indexes its table by window `k` of `vwWord` of the register's pieces. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open FormalRV.Audit.SharedGadgets.WordContract

theorem bitN_congr {x y i j : Nat} (h : x.testBit i = y.testBit j) : bitN x i = bitN y j := by
  unfold bitN; rw [h]

end FormalRV.Audit.SharedGadgets.Runway
