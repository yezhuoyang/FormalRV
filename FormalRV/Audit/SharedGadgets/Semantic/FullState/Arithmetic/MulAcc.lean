import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Adders.RelocMajRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.ConstAdd
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Full-state rows of `mulAccConst` and `mulAccConstLow`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulAcc` that read no
program: `macBinds`, `maclBinds`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulAcc` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `mulAccConst` and `mulAccConstLow` from the `ctrlAddConst` row only

Trip `i` adds `bit(x, i) * (cst * 2^i mod 2^bits)` into the accumulator through one `ctrlAddConst`
call. The loop is `PairAction.rangeOn` over the call's row (it admits only words with the work
band clear); the arithmetic is `mac_fold`, over the spec words. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)

/-! ### The two rows -/

abbrev macBinds (dim bits cst src acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("srcBase", src), ("accBase", acc),
    ("addBase", add)]

abbrev maclBinds (dim bits low cst src acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("low", low), ("cst", cst), ("srcBase", src),
    ("accBase", acc), ("addBase", add)]

structure MacGeom (dim bits src acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hsrc : src + bits ≤ acc

structure MaclGeom (dim bits low src acc add : Nat) : Prop where
  G : MacGeom dim bits src acc add
  hlow : low ≤ bits

end GEFullStatePilot
