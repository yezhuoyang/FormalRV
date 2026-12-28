import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.PrepareRunways
import FormalRV.QParamSpec.GenvCongr

/-!
# The parsed row of `gePrepareRunways`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunwaysRow`
that read no program: `prBinds`, `prOut`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunwaysRow` keeps the rows that
read `GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gePrepareRunways`: the parsed row, from its two calls' rows -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.Shared.FullState FormalRV.Audit.Shared.WordContract

/-! ### Pins -/

abbrev prBinds (dim bits cm N Ninv k gSep reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
    ("gSep", gSep), ("regBase", reg), ("accBase", acc), ("addBase", add)]

structure PrLk (cc : Ctx) (bits cm N Ninv k gSep reg acc add : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  cm : cc.lookupVar "cm" = (cm : ℂ)
  N : cc.lookupVar "N" = (N : ℂ)
  Ninv : cc.lookupVar "Ninv" = (Ninv : ℂ)
  k : cc.lookupVar "k" = (k : ℂ)
  gSep : cc.lookupVar "gSep" = (gSep : ℂ)
  reg : cc.lookupVar "regBase" = (reg : ℂ)
  acc : cc.lookupVar "accBase" = (acc : ℂ)
  add : cc.lookupVar "addBase" = (add : ℂ)

/-! ### Values -/

/-- the output column of the row -/
noncomputable def prOut (dim bits cm gSep N k reg acc add : Nat) (z : Nat) : Vec dim :=
  hadS ((bits + gSep - 1) / gSep * cm) •
    ∑ t ∈ Finset.range (2 ^ ((bits + gSep - 1) / gSep * cm)),
      word dim (prOutN bits cm gSep N k reg acc add z t)

end FormalRV.Audit.SharedGadgets.Runway
