# QParamSpec: what a source program promises

This layer reads `.prog` specifications and gives their assertions a shared state meaning. A proof must establish the parsed assertion for the actual source command.

## A small example

The sequence rule is $`\frac{\{P\}C\{R\}\quad\{R\}D\{Q\}}{\{P\}C;D\{Q\}}`$. For two X gates, $`|v\rangle\mapsto|1\oplus v\rangle\mapsto|v\rangle`$. Resource composition is checked separately.

Start with the [Hoare rules](Hoare/README.md). A basis-value argument must retain phase information before it can justify a coherent or entangled caller.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Basis/Rail.lean](Basis/Rail.lean)
- [Parser.lean](Parser.lean)
- [FromProg.lean](FromProg.lean)
- [Show.lean](Show.lean)
- [Programs.lean](Programs.lean)
- [ProgramsQ.lean](ProgramsQ.lean)
- [Oracles.lean](Oracles.lean)
- [GadgetLibrary.lean](GadgetLibrary.lean)
- [Hoare.lean](Hoare.lean)
- [Core/ProgramSource.lean](Core/ProgramSource.lean)

<details>
<summary>Additional modules in this directory</summary>

[BlockFieldCongr](BlockFieldCongr.lean), [CallFrameTwoWindow](CallFrameTwoWindow.lean), [CostCallLoop](CostCallLoop.lean), [CostEnvCongr](CostEnvCongr.lean), [CostSelfRec](CostSelfRec.lean), [DefEnvCongr](DefEnvCongr.lean), [DefEnvHoldsCongr](DefEnvHoldsCongr.lean), [ExprLemmas](ExprLemmas.lean), [GateLocality](GateLocality.lean), [GenvCongr](GenvCongr.lean), [IndexedBandChecks](IndexedBandChecks.lean), [LoweringDomain](LoweringDomain.lean), [Norm](Norm.lean), [OutcomesBornBound](OutcomesBornBound.lean), [ParserCheck](ParserCheck.lean), [ParserRecordReadCheck](ParserRecordReadCheck.lean), [PathResolveCheck](PathResolveCheck.lean), [Placement](Placement.lean), [ProgramSatisfiesItsSpec](ProgramSatisfiesItsSpec.lean), [QParamAst](QParamAst.lean), [QParamBinding](QParamBinding.lean), [QParamBridge](QParamBridge.lean), [QParamCompose](QParamCompose.lean), [QParamCtxCongr](QParamCtxCongr.lean), [QParamEval](QParamEval.lean), [QParamExpr](QParamExpr.lean), [QParamFromProg](QParamFromProg.lean), [QParamLayering](QParamLayering.lean), [QParamMeaning](QParamMeaning.lean), [QParamParser](QParamParser.lean), [RenameCongr](RenameCongr.lean), [SpecTripleCallFrame](SpecTripleCallFrame.lean), [SpecTripleConseq](SpecTripleConseq.lean), [SpecTripleLoop](SpecTripleLoop.lean), [SpecTripleMeasFrame](SpecTripleMeasFrame.lean), [SpecTripleSeqBasisWriter](SpecTripleSeqBasisWriter.lean).

</details>

Related guides: [Hoare](Hoare/README.md).
