import FormalRV.QParamSpec.QParam.QParamExpr

/-!
# Parsed bodies of the layout defines of the shared header

The header of `GE2021.shared.prog` defines the layout of the windowed arithmetic, and another
paper's source can state the same `define`. This module gives the parsed bodies that several define
tables are pinned to: the runway-layout bodies `geRegWidthBody`, `geSlotWidthBody`,
`gePieceCountBody` and `geCeilDivBody` (`regWidth`, `outWidth`, `pieceCount`, `ceilDiv`), which
GidneyEkera2021's and CainXu2026's runway and readout rows and the register words of
`FullState/Core/WordContract` read, and `zsBody`, the body of
`zoneStride(wExp, wMul) = 2*(wExp + wMul) + 2^halfLo(wExp + wMul) + 2^halfHi(wExp + wMul)`, the
width of one lookup zone, which `CainXu2026.prog` defines identically (GidneyEkera2021's
`FullState/Lookup/LoadedRow` `new_zoneStride_lookup` and CainXu2026's `Readout/Fourier/HoareIQFT`
`iqft_zoneStride_lookup` pin their tables to it).
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.SemanticProof

open FormalRV.QParamSpec

/-- The parsed body of `regWidth` in the `pieceCount(bits, gSep)*(2*pieceLen + 1)` form that
`CainXu2026.prog` declares. A row that reads the runway layout pins its define table to these bodies
by `rfl`: `SExpr.evalF` evaluates a `define` that does not resolve to `0`, so a renamed `pieceCount`
would collapse every band to width `0` and make the row vacuous. -/
def geRegWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

/-- `pieceCount(bits, gSep)*(pieceLen + 1)`: the body of `regWidth` (the data pieces and one
fold-carry slot per piece) and of `outWidth` (the shared lookup-output area) in
`GE2021.shared.prog`. -/
def geSlotWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul ((SExpr.var "pieceLen").add (.lit 1))

/-- The parsed body of `pieceCount(bits, gSep) = ceilDiv(bits, gSep)`. -/
def gePieceCountBody : SExpr := SExpr.app "ceilDiv" [.var "bits", .var "gSep"]

/-- The parsed body of `ceilDiv(x, y) = (x + y - 1)//y`. -/
def geCeilDivBody : SExpr := (((SExpr.var "x").add (.var "y")).sub (.lit 1)).fdiv (.var "y")

end FormalRV.Audit.SharedGadgets.SemanticProof

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.QParamSpec

/-- The parsed body of `zoneStride(wExp, wMul)`. -/
def zsBody : SExpr :=
  (((SExpr.lit 2).mul ((SExpr.var "wExp").add (.var "wMul"))).add ((SExpr.lit 2).pow
    (.app "halfLo" [(SExpr.var "wExp").add (.var "wMul")]))).add ((SExpr.lit 2).pow
      (.app "halfHi" [(SExpr.var "wExp").add (.var "wMul")]))

end FormalRV.Audit.SharedGadgets.FullState
