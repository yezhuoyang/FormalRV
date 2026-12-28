# QParamSpec: what a `.prog` program promises

[FormalRV](../../README.md) · [Language: QParam](../QParam/README.md) · [Next layer: QParamSpecPPM](../QParamSpecPPM/README.md) · [Spec grammar](QParam/GRAMMAR.md) · [Hoare rules](Hoare/README.md)

This folder reads `.prog` programs and their `spec` blocks and gives each clause one meaning on the
density semantics. [Parser](Parser.lean) turns `.prog` text into `Circ`, [FromProg](FromProg.lean)
makes the parse of a file a Lean constant (`prog_def`), and [Core/ProgramSource](Core/ProgramSource.lean)
reads a program stage given as one file or as a source folder. The spec language ([QParam/](QParam/))
parses `requires`, `assumes`, `ensures`, `outcomes` and `resource` and states the obligation
`specTriple` on the lowered command; the Hoare rules ([Hoare/](Hoare/README.md)) and the basis proof
path ([Basis/](Basis/README.md)) prove rows against it. A proof establishes the parsed clause for the
actual source command. The `.prog` → `.qppm` passes ([Descent](../Descent/README.md)), the `.qppm`
specifications ([QParamSpecPPM](../QParamSpecPPM/README.md)), the examples and the paper audits consume it.

## Example

The spec of the Primer's `mz` gadget, from [primer.prog/mz.spec.prog](../Examples/Primer/primer.prog/mz.spec.prog):

```
spec mz:
  requires   q0 < dim  ∧  0 < phaseDen  ∧  cb + 2 ≤ dim  ∧  q0 + 1 ≤ cb
  assumes    {{ (cos(theta) * |0⟩_q[q0])
                + ((ω(phaseNum, phaseDen) * sin(theta)) * |1⟩_q[q0]) }}
  ensures    {{ |0⟩_q[q0] }}
  outcomes   Pr[ c[cb] = 0 ] = (cos(theta))^2  ∧  Pr[ c[cb] = 1 ] = (sin(theta))^2
  resource   { toffoli: 0, t: 0, clifford: 1, rot: 0, meas: 1,
               depth: 2, width: 1, ops: 2, qubits: 1 }
```

`qparmspec_def mzReq from "FormalRV/Examples/Primer/primer.prog" for "mz"` makes the parsed block a
constant, and `mz_correct` ([Examples/Primer/Proof/LadderAndReleaseRows.lean](../Examples/Primer/Proof/LadderAndReleaseRows.lean))
proves `specTriple mzReq de fuel c dim C` for the lowered body `C`, under `CB + 1 ≤ dim` and
`Q + 1 ≤ CB`, which the `requires` implies. Because `ensures` is a writer, `specTriple` asks that the
projector onto $`|0\rangle`$ at `q0` fix the output state $`\mathcal E_C(\rho_{\mathrm{assumes}})`$;
`theta` and the phase are never evaluated. Sequential composition is the rule
$`\frac{\{P\}C\{R\}\quad\{R\}D\{Q\}}{\{P\}C;D\{Q\}}`$ (`SpecTriple.seqBasisWriter` when `R` is a basis
writer); resource composition is the separate judgment `SpecCost`.

## Layout

| Path | What it holds |
|---|---|
| [Basis/](Basis/README.md) | Basis-writer rows on the path `Circ → elabAt → toBaseCom → c_eval` ([Rail](Basis/Rail.lean), [BasisAct](Basis/BasisAct.lean), [MeasBasis](Basis/MeasBasis.lean)), and shared basis facts about arithmetic, cosets, phase tables, probabilities and readouts. |
| [Hoare/](Hoare/README.md) | Hoare rules on the density semantics tied to parsed specifications: basis and coherent rows, frames, measurements, readouts and record-conditioned rows ([Parsed](Hoare/Parsed.lean), [SourceRows](Hoare/SourceRows.lean), [KrausForm](Hoare/KrausForm.lean)). |
| [QParam/](QParam/) | The spec language in layers ([GRAMMAR.md](QParam/GRAMMAR.md)): expressions `SExpr` and logic `SProp'` ([QParamExpr](QParam/QParamExpr.lean)), assertions and blocks ([QParamAst](QParam/QParamAst.lean)), the parser ([QParamParser](QParam/QParamParser.lean)), `qparmspec_def` ([QParamFromProg](QParam/QParamFromProg.lean)), the meaning `specTriple` ([QParamMeaning](QParam/QParamMeaning.lean)), the resource judgment `SpecCost` ([QParamCompose](QParam/QParamCompose.lean)), depth keys, context congruence and evaluator steps. |
| [Triple/](Triple/) | Composition rules for `specTriple`: consequence, sequence through a basis-writer middle, loops, and the call and frame rule, also for a measuring callee. |
| [Congr/](Congr/) | One proof for two artifacts that state the same obligation: different `define` tables, a renamed parameter, different unread block fields. |
| [Cost/](Cost/) | Cost rules: a loop whose cell is a gadget call priced from the callee's cost lemma, the cost of a ground circuit independent of its environment, a gadget that calls itself twice. `row_at_point` proves the `resource` row of a program at concrete sizes. |
| [Core/](Core/) | Program stages as files or source folders (`ProgramSource.readText`, `program_str`), path resolution and `use` expansion ([SourceLoad](Core/SourceLoad.lean)), the older proposition layer `SProp` that `Parser.lean` still builds ([SpecAst](Core/SpecAst.lean)), the traversal `Ledger`, the wire-expression normaliser `normE`. |
| [Parser.lean](Parser.lean), [Parser/](Parser/), [Show.lean](Show.lean) | The `.prog` reader (declarations, expressions, statements and spec blocks, the file reader `parseFile` with its declaration checks) and the printer back to text. |
| [FromProg.lean](FromProg.lean) | The commands `prog_def`, `prog_env` and `spec_def`. |
| [Hoare.lean](Hoare.lean) | `{{ P }} C {{ Q }}` (`Triple P C Q`) on `BaseCom`, its notation and its rules. |
| [ProgramSatisfiesItsSpec.lean](ProgramSatisfiesItsSpec.lean), [OutcomesBornBound.lean](OutcomesBornBound.lean) | `specSat`, a program against every column of its block; a parsed `outcomes` row as a Born bound. |
| [Placement.lean](Placement.lean), [GateLocality.lean](GateLocality.lean), [CallFrameTwoWindow.lean](CallFrameTwoWindow.lean), [GenvCongr.lean](GenvCongr.lean) | The placement map of a call in the semantics; locality and the call rule with read and write windows; a row between sources declaring the same gadgets. |
| [LoweringDomain.lean](LoweringDomain.lean), [ExprLemmas.lean](ExprLemmas.lean), [IndexedBandChecks.lean](IndexedBandChecks.lean), [Norm.lean](Norm.lean) | The domain of `Circ.toBaseCom` and totality of the cost walk; `Ctx` and `BasisFn` lemmas; mapped bands; `GadgetSpec`, the Lean-stated obligation record. |
| [Programs.lean](Programs.lean), [ProgramsQ.lean](ProgramsQ.lean), [GadgetLibrary.lean](GadgetLibrary.lean), [Oracles.lean](Oracles.lean) | The five exercise programs as parses of their files, their gadget blocks against the library, the gadget environment `fullEnv`, every oracle as a `Circ`. |
| [ParserCheck.lean](ParserCheck.lean), [ParserRecordReadCheck.lean](ParserRecordReadCheck.lean), [PathResolveCheck.lean](PathResolveCheck.lean) | Build-time acceptance checks of the reader. |

## Entry points

- `specTriple`, `satisfiesWriter` ([QParam/QParamMeaning.lean](QParam/QParamMeaning.lean)); `SpecCost` ([QParam/QParamCompose.lean](QParam/QParamCompose.lean)); `specSat` ([ProgramSatisfiesItsSpec.lean](ProgramSatisfiesItsSpec.lean)).
- `qparmspec_def`, `qparmspec_defs` ([QParam/QParamFromProg.lean](QParam/QParamFromProg.lean)); `prog_def`, `spec_def` ([FromProg.lean](FromProg.lean)).
- `parseFile`, `parseChecked` ([Parser/FileAndChecks.lean](Parser/FileAndChecks.lean)); `FormalRV.ProgramSource.readText` ([Core/ProgramSource.lean](Core/ProgramSource.lean)), the only reader of program stage folders.
- `SpecTriple.seqBasisWriter`, `SpecTriple.loopChain`, `SpecTriple.weakenPost` ([Triple/](Triple/)); `Triple` ([Hoare.lean](Hoare.lean)).

## Check

- `lake build FormalRV.QParamSpec` builds the aggregator [FormalRV/QParamSpec.lean](../QParamSpec.lean).
- `lake build FormalRV.Examples.Primer.Proof.LadderAndReleaseRows` checks the example above.
- The default target `lake build FormalRV` builds most modules here; part of `Hoare/` and `Basis/`, `ProgramSatisfiesItsSpec`, `OutcomesBornBound`, `IndexedBandChecks` and `ParserRecordReadCheck` are outside it and are built by `lake build FormalRV.Targets.All`.
