import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunwayRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# `geInsertRunways` from its `geInsertRunway` rows: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunways` that read no
program: `IrLk`. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunways` keeps the rows that
read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `geInsertRunways` from its `geInsertRunway` rows only

After `k` insertions the register holds the partial encoding `rwPartN … k` of its binary value,
in uniform superposition over the `k` runway digits. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open CxGenvCongr FormalRV.QParamSpec.QParamSpec.DefCongr

/-! ### The row -/

structure IrLk (cc : Ctx) (bits cm gSep reg add : Nat) : Prop where
  bits : cc.lookupVar "bits" = (bits : ℂ)
  cm : cc.lookupVar "cm" = (cm : ℂ)
  gSep : cc.lookupVar "gSep" = (gSep : ℂ)
  reg : cc.lookupVar "regBase" = (reg : ℂ)
  add : cc.lookupVar "addBase" = (add : ℂ)

end GERunway
