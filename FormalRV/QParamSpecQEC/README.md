# FormalRV/QParamSpecQEC: resource claims of a `.qec` file

The spec layer over `FormalRV/QParamQEC`. `QParamQEC` refuses a file whose structure is wrong
(code parameters, merged-block sizes, extract ranges, the `program[...]` header). This directory
checks the file's cost: every key the file writes in its `resource { ... }` line must equal what
the parsed program counts. Nothing in the count is declared or transcribed; it is a walk over the
parsed statements.

Both modules are in the default build (`FormalRV.lean` imports `Pins`).

## Files

- `Spec.lean`: the counted cost and the check.
  - `QECCost`: merges (seams opened), ppms (logical Pauli products measured), extracts,
    decodes, allocs, magic.
  - `stmtCost`, `costOf`: the tree walk over a parsed `QecBody`.
  - `parseResource`, `declared`: read the `resource` line of the source text.
  - `specQECCostOK`: each key the file writes equals the count.
  - `resourceKeysPresent`: which keys the file writes. A file that writes no keys passes
    `specQECCostOK` trivially, so checks pair the two.
  - `qec_resource_def name from "path"`: bind a constant to the parsed `resource` line, so the
    claim and the program come from the same bytes.
- `Pins.lean`: `#guard` checks on `FormalRV/Examples/QECLanguage/cnot_surface_d3.qec`. It pins
  the parsed claim and the count, shows that each wrong value is refused, and shows that an
  empty claim passes `specQECCostOK` while `resourceKeysPresent` returns `[]`.

## Reusable entry points

- `QParamSpecQEC.Spec`: `costOf`, `specQECCostOK`, `resourceKeysPresent`, `qec_resource_def`.

## Where new code goes

- A new cost column: add it to `QECCost` and `stmtCost` in `Spec.lean`, and a control for it in
  `Pins.lean`.
- New `.qec` syntax or readers: `FormalRV/QParamQEC`.
- Resource claims after lowering to `.sysprog`: `FormalRV/QParamSpecSys`.
- Proofs that a compiler pass preserves meaning: `FormalRV/Compile/Passes` and
  `FormalRV/Compile/SysPasses`.

Files are read with `FormalRV.QParamSpec.Core.SourceLoad.loadProg`, which handles program stage
folders (`docs/design/PROGRAM_STAGE_FOLDERS.md`).
