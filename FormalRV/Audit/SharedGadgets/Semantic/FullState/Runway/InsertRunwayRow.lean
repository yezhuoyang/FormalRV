import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# The parsed row of `geInsertRunway`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunwayRow` that
read no program: `InsLk`. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunwayRow`
keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `geInsertRunway`: the parsed row -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr

/-! ### The row -/

structure InsLk (cc : Ctx) (bits cm gSep p reg add : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  cm : cc.lookupVar "cm" = (cm : ℂ)
  gSep : cc.lookupVar "gSep" = (gSep : ℂ)
  p : cc.lookupVar "p" = (p : ℂ)
  reg : cc.lookupVar "regBase" = (reg : ℂ)
  add : cc.lookupVar "addBase" = (add : ℂ)

end FormalRV.Audit.SharedGadgets.Runway
