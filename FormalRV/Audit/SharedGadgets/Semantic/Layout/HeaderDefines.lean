import FormalRV.QParamSpec.QParam.QParamExpr

/-!
# Parsed bodies of the layout defines of the shared header

The header of `GE2021.shared.prog` defines the layout of the windowed arithmetic, and another paper's source
can state the same `define`. This module gives the parsed body that both define tables are pinned to:
`zsBody`, the body of `zoneStride(wExp, wMul) = 2*(wExp + wMul) + 2^halfLo(wExp + wMul) + 2^halfHi(wExp + wMul)`,
the width of one lookup zone, which `CainXu2026.prog` defines identically (GidneyEkera2021's
`FullState/Lookup/LoadedRow` `new_zoneStride_lookup` and CainXu2026's `Readout/Fourier/HoareIQFT`
`iqft_zoneStride_lookup` pin their tables to it).
-/

set_option autoImplicit false

namespace GEFullStatePilot

open FormalRV.QParamSpec.QParamSpec

/-- The parsed body of `zoneStride(wExp, wMul)`. -/
def zsBody : SExpr :=
  (((SExpr.lit 2).mul ((SExpr.var "wExp").add (.var "wMul"))).add ((SExpr.lit 2).pow
    (.app "halfLo" [(SExpr.var "wExp").add (.var "wMul")]))).add ((SExpr.lit 2).pow
      (.app "halfHi" [(SExpr.var "wExp").add (.var "wMul")]))

end GEFullStatePilot
