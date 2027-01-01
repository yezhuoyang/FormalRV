# QParamQEC: the .qec language

[FormalRV](../../README.md) · [Previous layer: QParamPPM](../QParamPPM/README.md) · [Next layer: QParamSys](../QParamSys/README.md) · [Specifications: QParamSpecQEC](../QParamSpecQEC/README.md) · [Codes](../QEC/README.md)

A `.qec` program runs a `.qppm` program on encoded blocks of declared codes. Its file opens with a
`codes:` block (stabilizer rows and logical representatives, or a merged code built from a base code),
and its statements make lattice surgery explicit: `alloc` and `prepare` of ancilla bands, `merge`,
`extract`, `decode`, `split` and `frame`, magic-state requests and transversal gates. Qubits are
virtual and fully connected, and every ancilla band is allocated once (SSA). The OCaml compiler emits
`.qec` from `.qppm` (`compiler/lib/qppm_to_qec`) and lowers it to `.sysprog`
(`compiler/lib/qec_to_sys`). This folder holds the Lean syntax, readers, printer, index expressions,
code layout and resource model of the language. Its per-statement ideal semantics is `QecSemantics` in
[Compile/Passes](../Compile/Passes/README.md), and the total reader the compiler proofs use is
`ArtifactRead.target` in [Compile/Artifact](../Compile/Artifact/ArtifactRead.lean).

## Example

The measure-and-reset program (measure qubit 0 into `c[0]`, then apply `X` when `c[0]` is 1), compiled
alone on the surface code $`[[9,1,3]]`$, gives this `.qec` program:

```
program[LogicData: 1, c: 24, ancilla: 31] (Surface[1] LogicData, Surface[0] LogicalAncilla):
  alloc ancilla[0,1)
  prepare |+> -> ancilla[0,1)
  alloc ancilla[1,7)
  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved
  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)
  decode rounds=3 syndrome[0,24)
  decode rounds=3 c[0,6)
  Z[LogicData[0][0]] = split LogicDataMerged0
  frame on c[4,6) X[LogicData[0][0]]
```

The header declares one `Surface` block for the data and none for logical ancillas. The helper
`ancilla[0,1)` is prepared in $`|+\rangle`$; the merge measures logical $`Z`$ of block 0, logical 0,
through the merged code `merged1` (declared in the `codes:` block as a canonical product of `Surface`),
with its seam checks on `ancilla[1,7)` and records in `c[0,6)`; three rounds of syndrome extraction on
the merged block fill `syndrome[0,24)`; both record sets are decoded; the split returns the block; and
the reset's `X` becomes a Pauli-frame update conditioned on `c[4,6)`. The same gadget with symbolic addresses is
[Examples/Primer/primer.qec/mz.qec](../Examples/Primer/primer.qec/mz.qec), and the `codes:` block it uses
is [primer.qec/primer.qec](../Examples/Primer/primer.qec/primer.qec). Under `FormalRV/` a `.qec` program is
stored as a stage folder ([PROGRAM_STAGE_FOLDERS.md](../../docs/design/PROGRAM_STAGE_FOLDERS.md)).

## Layout

| File | What it holds |
|---|---|
| [Syntax.lean](Syntax.lean) | The executable syntax, the image of `compiler/lib/syntax/qec/qec_ast.ml`: bands and logical factors, record selectors, `Stmt`, `Prog`, `Gadget`, code declarations (`CodeBlock`, `CodeOper`), noise declarations, `File` and `SourceFile`. |
| [IdxExpr.lean](IdxExpr.lean), [IdxRead.lean](IdxRead.lean), [OfGExpr.lean](OfGExpr.lean), [TableMax.lean](TableMax.lean) | Index expressions (an `abbrev` of the shared `NExpr`), their reader, the translation of source parameter expressions, and the table maximum with its laws. |
| [Layout.lean](Layout.lean), [CodeRegistry.lean](CodeRegistry.lean), [ResourceModel.lean](ResourceModel.lean) | The `codes:` declaration and its addresses `family[block][logical]`, the registry of lifted-product codes too large to write inline, and the physical resource model (patch qubits, checks and CNOTs per round). |
| [Parser.lean](Parser.lean), [ParserProgram.lean](ParserProgram.lean), [FromQec.lean](FromQec.lean) | Reader of `codes:` lines and of the `program[...]` section into a flat statement list, and the command `qec_def name from "f.qec"` that defines a constant as the parse of a file. |
| [File.lean](File.lean), `File/` | The parametric reader (`parseQecSource`, `parseQecFile`): loops stay loops, and `if` and calls become one-trip loops; address ranges and totals are checked at the file's `witness` points, and the `resource` line is an obligation. It produces the legacy `QECProg` of [QEC/Kernel](../QEC/README.md). |
| [Statements.lean](Statements.lean), [Render.lean](Render.lean) | Statement builders over logical addresses, and the printer (`renderFile`, `renderLibrary`). |
| [DelimitedText.lean](DelimitedText.lean), [StringPrefix.lean](StringPrefix.lean) | Text helpers shared with the `.sysprog` reader. |
| `*Pins.lean`, [TableMaxFileControls.lean](TableMaxFileControls.lean) | `#guard` checks and negative controls for the modules above. |

New definitions of the language go here; proofs about passes go to [Compile](../Compile/README.md) and
code definitions to [QEC](../QEC/README.md).

## Entry points

- `Stmt`, `Prog` and `File` in [Syntax.lean](Syntax.lean).
- `qec_def` (`elabQecDef`) in [FromQec.lean](FromQec.lean).
- `parseQecFile` in [File/FileReader.lean](File/FileReader.lean).
- `QecDecl` and `addrOK` in [Layout.lean](Layout.lean); `patchPhys` and `roundCost` in [ResourceModel.lean](ResourceModel.lean).

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.QParamQEC.FilePins FormalRV.QParamQEC.FromQecPins FormalRV.QParamQEC.LayoutPins FormalRV.QParamQEC.StatementsPins
```

Every module here is in the default target. A `.qec` file read by `qec_def` is not tracked by Lake, so
after editing one, re-elaborate its reading module with `lake env lean <module file>`. The OCaml reader
is tested from `compiler/` with `dune exec test/qec_admission/qec_text_input_tests.exe`.
