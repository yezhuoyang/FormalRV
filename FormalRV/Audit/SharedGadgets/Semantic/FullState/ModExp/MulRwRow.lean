import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed row of `gMultiplicationRwLoaded` with runways: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwRow` that read no
program: `rmBinds`. Beverland2022, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gMultiplicationRwLoaded` with runways: the parsed row and its words' values -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.SharedGadgets.WordContract

/-! ### The row's words -/

/-- the row's names: the multiplication's, and the lookup-output area -/
abbrev rmBinds (dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb ++ [("outBase", ob)]

end FormalRV.Audit.SharedGadgets.Runway
