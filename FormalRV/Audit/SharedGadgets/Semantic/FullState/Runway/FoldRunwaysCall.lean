import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# Parsed calls of `geFoldRunways` and `geUnfoldRunways`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall` that read no
program: `FaLk`. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall` keeps the rows
that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `geFoldRunways` / `geUnfoldRunways` from their per-runway rows only -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open CxGenvCongr FormalRV.QParamSpec.QParamSpec.DefCongr

/-! ### The parsed rows -/

structure FaLk (cc : Ctx) (bits G L R ob : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  gSep : cc.lookupVar "gSep" = (G : ℂ)
  pieceLen : cc.lookupVar "pieceLen" = (L : ℂ)
  R : cc.lookupVar "R" = (R : ℂ)
  out : cc.lookupVar "outBase" = (ob : ℂ)

end GERunway
