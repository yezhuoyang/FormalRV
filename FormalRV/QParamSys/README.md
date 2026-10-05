# FormalRV/QParamSys: the `.sysprog` reader

Lean reader for `.sysprog`, the system-layer language the OCaml compiler emits from `.qec`.
The syntax types are not defined here: they are `FormalRV/System/SysProg.lean`, which
`compiler/lib/sys_ast.ml` mirrors. This directory parses `.sysprog` text into those types,
binds Lean constants to the parse of a file, and checks that printing and reading back give the
same tree. Resource claims of a `.sysprog` file are checked in `FormalRV/QParamSpecSys`.

For current counts and importers run `python scripts/codemap/codemap.py area FormalRV/QParamSys`.

## Files

- `Parser.lean`: the `.sysprog` reader, written against the grammar. A parsed listing holds
  the machine parameters, symbolic parameters, gadgets and program, as `SysProg` terms.
- `FromSys.lean`: the `sys_def name from "path"` command, plus the reflection instances it
  needs. It loads files with `FormalRV.QParamSpec.Core.SourceLoad.loadProg`, which reads
  program stage folders (`docs/design/PROGRAM_STAGE_FOLDERS.md`).
- `RoundTrip.lean`: print, read back, compare as trees. Default build.
- `ChunkedRoundTrip.lean`: the per-gadget check used for large files, compared against the
  whole-file check, including corruptions at chunk boundaries. Default build.
- `TableMaxRoundTrip.lean`: controls that commas inside `tablemax(...)` and brackets inside
  table reads do not split fields. Built by `lake build FormalRV.Targets.All` through
  `FormalRV/Examples/ResourceComposition/TableReader.lean`, not by the default target.
- `EmittedRoundTrip.lean`: readback controls for signed symbolic rotations and runtime guard
  blocks. No target or script builds it.

`Parser.lean` and `FromSys.lean` are reached from the default build through the round-trip
modules and `FormalRV/QParamSpecSys`.

## Reusable entry points

- `QParamSys.Parser`: parse `.sysprog` text. `scripts/lean_checks/CheckExampleSysSpecs.lean` opens it, and
  `ftq_vm/audit.py` lists `Parser.lean` among the files it watches.
- `QParamSys.FromSys` (`sys_def`): bind a constant to the parse of a file. Imported by the
  `FormalRV/Examples` system checks and by `FormalRV/QParamSpecSys`.
- Delimiter handling is shared with the `.qec` reader: `FormalRV/QParamQEC/DelimitedText.lean`.

## Where new code goes

Language-level code only: reader changes and their round-trip checks.

- New `.sysprog` syntax: change `FormalRV/System/SysProg.lean`, `compiler/lib/sys_ast.ml` and
  `Parser.lean` together, and add a round-trip control here.
- Resource specifications and certificates: `FormalRV/QParamSpecSys`.
- Proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`.

## Related

- The machine record: `FormalRV/System/Machine.lean`, imported by
  `FormalRV/QParamSpecSys/Spec.lean`. `Parser.lean` reads a listing's `machine { ... }` block as
  `(name, value, unit)` entries (`machineEntries`); on the OCaml side
  `compiler/lib/machine_decl.ml` reads the authored machine.
- Executable checkers of `.sysprog` files: `ftq_vm/`.
- Design: `docs/design/SYSTEM_LAYER_DESIGN.md`, `docs/design/QEC_TO_SYS_PASSES.md`.
