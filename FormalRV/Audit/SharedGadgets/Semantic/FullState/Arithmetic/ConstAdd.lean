import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Adders.RelocMajRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.PrepConst
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Full-state rows of `addConstInto` and `ctrlAddConst`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.ConstAdd` that read no
program: `aciBinds`, `cacBinds`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.ConstAdd` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `addConstInto` and `ctrlAddConst` from their callees' rows only

Both are prep, add, unprep. Each callee is used through its parsed call theorem and its row's
action; the composite is `const_add_word`, register arithmetic on the spec words. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)

abbrev aciBinds (dim bits cst acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("accBase", acc), ("addBase", add)]

abbrev cacBinds (dim bits cst ctrl acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("ctrlIdx", ctrl), ("accBase", acc),
    ("addBase", add)]

/-! ### `ctrlAddConst` -/

structure CacGeom (dim bits ctrl acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hctrl : ctrl < dim
  hacc : ctrl < acc ∨ acc + bits ≤ ctrl
  hadd : ctrl < add ∨ add + bits + 1 ≤ ctrl

end GEFullStatePilot
