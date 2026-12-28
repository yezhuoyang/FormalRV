import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwRow
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.GenvCongr

/-!
# Parsed call and row action of `gMultiplicationRwLoaded` with runways: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall` that read
no program: `RMGeom`. Beverland2022, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gMultiplicationRwLoaded` with runways: requires, parsed call, row action -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.SharedGadgets.WordContract

/-- the requires, as stated, over the values -/
structure RMGeom (dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb : Nat) : Prop where
  hnW : 0 < nW
  hwM : 0 < wM
  hwE : 0 < wE
  hnWc : nW = (Shared.Runway.vwWidthN ((bits + g - 1) / g) g L + wM - 1) / wM
  hpw : pb + (bits + g - 1) / g * (L + 1) ≤ wb
  hwo : wb + (bits + g - 1) / g * (L + 1) ≤ ob
  hoz : ob + (bits + g - 1) / g * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + 2 * nW * laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hgL : g < L
  hL2 : L < 2 * g
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)

end FormalRV.Audit.SharedGadgets.Runway
