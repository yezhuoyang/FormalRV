import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwEnc
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunways
import FormalRV.QParamSpec.GenvCongr

/-!
# The word arithmetic of `gePrepareRunways`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunways` that
read no program: `prZ0N`, `PrGeom`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunways` keeps the rest.
-/

set_option autoImplicit false

/-! ## `gePrepareRunways` from its two callees' rows only

The `cosetPrepFromZero` row prepares the padded coset of `k` in binary; the `geInsertRunways`
row inserts every runway into each coset branch. The two uniform indices merge into one. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract

/-! ### Words -/

/-- the admitted input: the register's value area, accumulator and work band clear -/
def prZ0N (bits cm gSep reg acc add z : Nat) : Nat :=
  setRegN (prepZeroN (bits + cm) reg acc add z) reg ((bits + gSep - 1) / gSep * (gSep + cm)) 0

/-- branch `t`: coset seed `t mod 2^cm`, runway digits `t / 2^cm` -/
def prOutN (bits cm gSep N k reg acc add z t : Nat) : Nat :=
  setRegN (prepZeroN (bits + cm) reg acc add z) reg ((bits + gSep - 1) / gSep * (gSep + cm))
    (Shared.Runway.rwEncN gSep cm ((bits + gSep - 1) / gSep) (k + t % 2 ^ cm * N) (t / 2 ^ cm))

structure PrGeom (dim bits cm gSep N Ninv k reg acc add : Nat) : Prop where
  hcm : 0 < cm
  hcg : cm < gSep
  hb : 0 < bits
  hk : k < N
  hodd : N % 2 = 1
  hN : N < 2 ^ bits
  hinv : N * Ninv % 2 ^ (bits + cm) = 1
  hNi : Ninv < 2 ^ (bits + cm)
  hra : reg + (bits + gSep - 1) / gSep * (gSep + cm) ≤ acc
  hac : acc + bits + cm ≤ add
  hfit : add + bits + cm + 1 ≤ dim

end FormalRV.Audit.SharedGadgets.Runway
