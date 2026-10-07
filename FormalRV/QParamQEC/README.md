# QParamQEC: encoded operations and extraction

The `.qec` representation adds code declarations, encoded operands, fresh helper bands, extraction and decoding structure. It is the boundary between logical measurements and a timed physical program.

## A small example

An ancilla band `ancilla[3,7)` contains four virtual identities. A fresh band for the next iteration prevents aliasing; it does not mean all identities remain physically live forever.

The system compiler supplies allocation lifetimes and schedules. [QParamSpecQEC](../QParamSpecQEC/README.md) checks structural counts; [QParamSpecSys](../QParamSpecSys/README.md) checks physical resource certificates.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Syntax.lean](Syntax.lean)
- [IdxExpr.lean](IdxExpr.lean)
- [IdxRead.lean](IdxRead.lean)
- [OfGExpr.lean](OfGExpr.lean)
- [TableMax.lean](TableMax.lean)
- [DelimitedText.lean](DelimitedText.lean)
- [StringPrefix.lean](StringPrefix.lean)
- [File.lean](File.lean)
- [Parser.lean](Parser.lean)
- [ParserProgram.lean](ParserProgram.lean)

<details>
<summary>Additional modules in this directory</summary>

[AncBand](AncBand.lean), [CodeRegistry](CodeRegistry.lean), [Examples](Examples.lean), [FilePins](FilePins.lean), [FromQec](FromQec.lean), [FromQecPins](FromQecPins.lean), [Layout](Layout.lean), [LayoutPins](LayoutPins.lean), [OfGExprPins](OfGExprPins.lean), [Render](Render.lean), [ResourceModel](ResourceModel.lean), [ResourceModelPins](ResourceModelPins.lean), [Statements](Statements.lean), [StatementsPins](StatementsPins.lean), [SurfaceFill](SurfaceFill.lean), [TableMaxFileControls](TableMaxFileControls.lean).

</details>
