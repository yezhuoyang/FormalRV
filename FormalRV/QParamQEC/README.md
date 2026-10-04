# FormalRV/QParamQEC: the `.qec` language

Lean definition of `.qec`, the QEC-layer language between `.qppm` and `.sysprog`. In `.qec`,
qubits are virtual and fully connected, and every preparation gets a fresh ancilla block (SSA).
Routing and geometry belong to the system layer. The readers here turn `.qec` text into Lean
terms, so a theorem is about the parsed file and not about a hand-written copy of it. Cost
claims are checked in `FormalRV/QParamSpecQEC`.

All modules in this directory are in the default build. For current counts and importers run
`python scripts/codemap/codemap.py area FormalRV/QParamQEC`.

## Files

Language core:

- `Syntax.lean`: the executable QEC syntax. It is the Lean image of `compiler/lib/qec_ast.ml`,
  so a grammar change touches both. Most of its importers are the compiler-export checks in
  `FormalRV/Examples/CompilerExport`.
- `IdxExpr.lean`: the index expression type. It is an abbreviation of `FormalRV.Symbolic.NExpr`
  (`FormalRV/Core/Symbolic/NExpr.lean`).
- `IdxRead.lean`: reader for `IdxExpr` (precedence climbing).
- `OfGExpr.lean`: translation from source parameter expressions to `IdxExpr`.
- `TableMax.lean`: semantics of `tablemax` and the compiler's table-bound rule.
- `DelimitedText.lean`: bracket-depth splitting, shared with the `.sysprog` reader.
- `StringPrefix.lean`: the `String.startsWith` lemma the readers use.

Readers and printer:

- `File.lean`: the full-file reader. Text in, a `QecFile` out whose program is a `QECProg`
  (`FormalRV/QEC/Kernel/Syntax.lean`). Loops stay loops; `if` and `call` are derived forms.
- `Parser.lean`, `ParserProgram.lean`: the statement-list reader (`codes:` block and
  `program[...]` section into `QecDecl` and `List QECStmt`, the statement type of
  `FormalRV/QEC/Kernel/Syntax.lean`). `qec_def` uses it.
- `FromQec.lean`: the `qec_def name from "path"` command.
- `CodeRegistry.lean`: codes with a known logical basis, which register-backing types need.
- `Render.lean`: the printer, `QecFile` back to text.

Layout and resource model (used by the Lean resource AST and hand-authored examples; the OCaml
compiler allocates bands in `compiler/lib/rules1.ml`):

- `Layout.lean`: the `codes:` declaration and the addressing it allows.
- `Statements.lean`: `merge` / `extract` / `frameUpd` over logical addresses.
- `ResourceModel.lean`: per-round syndrome-extraction cost from the stabilizer group.
- `AncBand.lean`, `SurfaceFill.lean`: ancilla bands and the syndrome/ancilla surface fields.
- `Examples.lean`: runnable `#eval` explorations behind `docs/design/QEC_SURFACE_DESIGN.md`.

Checks (leaf modules imported only by `FormalRV.lean`): `FilePins.lean`, `FromQecPins.lean`,
`LayoutPins.lean`, `OfGExprPins.lean`, `ResourceModelPins.lean`, `StatementsPins.lean`,
`TableMaxFileControls.lean`. Sample inputs are in `FormalRV/Examples/QECLanguage`.

## Reusable entry points

- `QParamQEC.Syntax` for the executable syntax.
- `QParamQEC.File` to read a whole file; `QParamQEC.Render` to print one.
- `QParamQEC.FromQec` (`qec_def`) to bind a constant to the parse of a file.
- `QParamQEC.IdxExpr`, `QParamQEC.IdxRead`, `QParamQEC.TableMax`.
- `QParamQEC.ResourceModel` for syndrome-extraction cost.
- `QParamQEC.DelimitedText`, also used by `FormalRV/QParamSys`.

## Where new code goes

Language-level definitions only: syntax, readers, the printer and their checks.

- Ideal semantics of `.qec` statements: `FormalRV/Compile/Passes/QecSemantics.lean`.
- Proofs about `.qppm` to `.qec` passes: `FormalRV/Compile/Passes`.
- Proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`.
- Resource claims of a `.qec` file: `FormalRV/QParamSpecQEC`.

A `.qec` program stage can be a folder (`docs/design/PROGRAM_STAGE_FOLDERS.md`). Commands that
read files load them with `FormalRV.QParamSpec.Core.SourceLoad.loadProg`, which reads stage
folders through `FormalRV.ProgramSource.readText`. New file-reading code must use the same
loader, never a raw file read.

## Related

- `FormalRV/QEC/Kernel/Syntax.lean` (`QECStmt`, `QECProg`): the older QEC IR that
  `ParserProgram.lean` and `File.lean` produce.
- `FormalRV/QEC/Parametric/Syntax.lean` (`QecStmtS`): the parametric QEC IR that
  `Statements.lean` emits.
- Design: `docs/design/QEC_SURFACE_DESIGN.md`, `docs/design/QPPM_TO_QEC_PASSES.md`,
  `docs/design/MULTICODE_LAYOUT.md`, `docs/design/QEC_STORAGE_SURGERY_CAPABILITIES.md`.
- OCaml: `compiler/lib/qec_ast.ml`, `compiler/lib/qec_print.ml`, `compiler/bin/prepare_qec.ml`.
