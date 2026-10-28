# QParamSpec: what a source program promises

[Documentation guide](../../docs/README.md) · [Conventions](../../docs/reference/CONVENTIONS.md)

This layer reads `.prog` programs and their `spec` blocks and gives the assertions one state meaning.
[Parser](Parser.lean) turns `.prog` text into `Circ`, [FromProg](FromProg.lean) makes the parse of a
file a Lean constant (`prog_def`), and [Core/ProgramSource](Core/ProgramSource.lean) reads a program
stage given as a file or as a source folder. The spec language ([QParam/](QParam/)) parses `requires`,
`assumes`, `ensures`, `outcomes` and `resource` and gives each its meaning; the Hoare rules and the
basis proof path prove rows against that meaning. A proof must establish the parsed assertion for the
actual source command. The `.prog` → `.qppm` pass chain (`FormalRV/Descent`), the PPM layer, the
examples and the paper audits consume it.

The sequence rule is $`\frac{\{P\}C\{R\}\quad\{R\}D\{Q\}}{\{P\}C;D\{Q\}}`$. For two X gates,
$`|v\rangle\mapsto|1\oplus v\rangle\mapsto|v\rangle`$. Resource composition is checked separately.
Start with the [Hoare rules](Hoare/README.md). A basis-value argument must retain phase information
before it can justify a coherent or entangled caller.

| Folder | Subject | Main modules |
|---|---|---|
| [Basis/](Basis/README.md) | Basis-writer rows on the one proof path `Circ → elabAt → toBaseCom → c_eval`, and shared basis facts about arithmetic, cosets, phase tables, probabilities and readouts. | [Rail](Basis/Rail.lean), [BasisAct](Basis/BasisAct.lean), [MeasBasis](Basis/MeasBasis.lean) |
| [Congr/](Congr/) | One proof for two artifacts that state the same obligation: different definition tables, different spellings of a parameter, different block fields. | [DefEnvCongr](Congr/DefEnvCongr.lean), [DefEnvHoldsCongr](Congr/DefEnvHoldsCongr.lean), [RenameCongr](Congr/RenameCongr.lean), [BlockFieldCongr](Congr/BlockFieldCongr.lean) |
| [Core/](Core/) | Program stages as files or source folders (`program_str`), path to source text, the proposition layer `SProp` with its interpreter, the structural traversal of an elaborated `Circ`, and the wire-expression normaliser `normE`. | [ProgramSource](Core/ProgramSource.lean), [SourceLoad](Core/SourceLoad.lean), [SpecAst](Core/SpecAst.lean), [Ledger](Core/Ledger.lean) |
| [Cost/](Cost/) | Cost rules: a loop whose cell is a gadget call priced from the callee's cost lemma, `Circ.costN?` independent of its environment on a ground circuit, and a gadget that calls itself twice. | [CostCallLoop](Cost/CostCallLoop.lean), [CostEnvCongr](Cost/CostEnvCongr.lean), [CostSelfRec](Cost/CostSelfRec.lean) |
| [Hoare/](Hoare/README.md) | Hoare rules on the density semantics tied to parsed specifications: basis and coherent rows, frames, measurements, readouts and record-conditioned rows. | [Parsed](Hoare/Parsed.lean), [SourceRows](Hoare/SourceRows.lean), [KrausForm](Hoare/KrausForm.lean) |
| [QParam/](QParam/) | The spec language in layers (grammar: [GRAMMAR.md](QParam/GRAMMAR.md)): numeric tower and logic, state assertions, parser, the obligation as a Lean constant (`qparmspec_def`), its meaning on the canonical path, the structural rules of the resource judgment and the context congruence. | [QParamExpr](QParam/QParamExpr.lean), [QParamParser](QParam/QParamParser.lean), [QParamMeaning](QParam/QParamMeaning.lean), [QParamCompose](QParam/QParamCompose.lean) |
| [Triple/](Triple/) | Composition rules for `specTriple`: consequence, sequence through a basis-writer middle, the call and frame rule (also for a measuring callee) and the loop rule. | [SpecTripleConseq](Triple/SpecTripleConseq.lean), [SpecTripleSeqBasisWriter](Triple/SpecTripleSeqBasisWriter.lean), [SpecTripleCallFrame](Triple/SpecTripleCallFrame.lean), [SpecTripleLoop](Triple/SpecTripleLoop.lean) |

Files here: [Parser](Parser.lean) (an index of its parts in [Parser/](Parser/)) and [Show](Show.lean) (`.prog` text to `Circ` and back),
[FromProg](FromProg.lean) (`prog_def`), [Programs](Programs.lean) and [ProgramsQ](ProgramsQ.lean) (the
parametric programs and their gadget blocks, each the parse of its file),
[GadgetLibrary](GadgetLibrary.lean) (the gadget environment they resolve against),
[Oracles](Oracles.lean) (every oracle as a parametric circuit), [Hoare](Hoare.lean) (`Triple P C Q` and
its rules), [ProgramSatisfiesItsSpec](ProgramSatisfiesItsSpec.lean) (program ⊨ spec, every column),
[OutcomesBornBound](OutcomesBornBound.lean) (a parsed `outcomes` row as a Born bound),
[Placement](Placement.lean) (the `@map` of a call in the semantics), [GateLocality](GateLocality.lean)
and [CallFrameTwoWindow](CallFrameTwoWindow.lean) (locality and the call rule with read and write
windows), [GenvCongr](GenvCongr.lean) (a row between sources declaring the same gadgets),
[LoweringDomain](LoweringDomain.lean) (the canonical path's domain and the cost walk's totality),
[ExprLemmas](ExprLemmas.lean) (`Ctx` and `BasisFn` lemmas), [IndexedBandChecks](IndexedBandChecks.lean)
(`mapped_wires`, `mapped_length`), [Norm](Norm.lean) (`GadgetSpec`, the Lean-stated obligation record
the parsed `spec` lines replace), [ParserCheck](ParserCheck.lean),
[ParserRecordReadCheck](ParserRecordReadCheck.lean) and [PathResolveCheck](PathResolveCheck.lean)
(acceptance checks of the reader).

Check: `lake build FormalRV.QParamSpec` (the layer's aggregator); `lake build FormalRV.Targets.All` builds every module in the subfolders.
