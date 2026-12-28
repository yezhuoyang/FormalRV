import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# Parsed calls of `geFoldRunways` and `geUnfoldRunways`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall` that
read no program: `FaLk`. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall`
keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `geFoldRunways` / `geUnfoldRunways` from their per-runway rows only -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr

/-! ### The parsed rows -/

structure FaLk (cc : Ctx) (bits G L R ob : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  gSep : cc.lookupVar "gSep" = (G : ℂ)
  pieceLen : cc.lookupVar "pieceLen" = (L : ℂ)
  R : cc.lookupVar "R" = (R : ℂ)
  out : cc.lookupVar "outBase" = (ob : ℂ)

end FormalRV.Audit.SharedGadgets.Runway
