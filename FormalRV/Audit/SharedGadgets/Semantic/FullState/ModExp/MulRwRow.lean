import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed row of `gMultiplicationRwLoaded` with runways: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwRow` that read no program:
`rmBinds`. Beverland2022, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwRow` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gMultiplicationRwLoaded` with runways: the parsed row and its words' values -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open GEFullStatePilot GEWordContract

/-! ### The row's words -/

/-- the row's names: the multiplication's, and the lookup-output area -/
abbrev rmBinds (dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb ++ [("outBase", ob)]

end GERunway
