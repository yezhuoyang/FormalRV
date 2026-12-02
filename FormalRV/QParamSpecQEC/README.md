# QParamSpecQEC: resource claims of .qec files

[FormalRV](../../README.md) · [The .qec language](../QParamQEC/README.md) · [Previous: QParamSpecPPM](../QParamSpecPPM/README.md) · [Next: QParamSpecSys](../QParamSpecSys/README.md)

A `.qec` file may end with a `resource { ... }` line that claims its own structural counts. This folder
counts the parsed program and holds the file to that claim: one module defines the count and the check,
the other runs it on an example with negative controls. The counts are syntactic (seams, measured
products, extraction, decode, allocation and magic statements); they are not a physical runtime or a
qubit bound, which the system layer certifies ([QParamSpecSys](../QParamSpecSys/README.md)). The meaning
of a `.qec` program is its per-statement semantics `QecSemantics` in [Compile/Passes](../Compile/Passes/README.md).

## Example

[Examples/QECLanguage/cnot_surface_d3.qec](../Examples/QECLanguage/cnot_surface_d3.qec) measures
$`Z_0 Z_1`$ and then $`X_1 X_2`$ on three surface-code blocks and extracts block 1 once more. Its program
part ends with its claim:

```
  extract P[1][0] rounds=3 -> c[96,120)
  decode rounds=3 c[96,120)

resource { merges: 2, extracts: 3, decodes: 3, magic: 0 }
```

[Pins.lean](Pins.lean) binds the file with `qec_def`, reads the claim from the file's own line, and
checks `costOf cnotBody == ⟨2, 2, 3, 3, 0, 0⟩` (merges, products, extracts, decodes, allocations, magic)
and `specQECCostOK cnotBody cnotRes == true`. A wrong claim such as `merges: 3` is refused. A
`mergeBatch` of three products counts as one merge and three products, so a high-rate seam shows in
the `ppms` column, not in `merges`.

Two cautions are pinned there too. A file that writes no key passes vacuously, so each check is paired
with `resourceKeysPresent`. The flat reader emits no statement for `alloc` lines, so the `allocs`
count is zero on every parsed file and is not evidence.

## Layout

| File | What it holds |
|---|---|
| [Spec.lean](Spec.lean) | `QECCost`, `stmtCost` and `costOf` (a walk over the statements that `qec_def` reads, the `QECStmt` list of `QEC/Kernel/Syntax.lean`), `parseResource` and `declared` (the file's `resource` line), `specQECCostOK` (every written key equals the count), `resourceKeysPresent`, and the command `qec_resource_def`. |
| [Pins.lean](Pins.lean) | The checks above on `cnot_surface_d3.qec`, the `mergeBatch` counting rule and the negative controls. |

## Entry points

- `costOf` and `specQECCostOK` in [Spec.lean](Spec.lean).
- `qec_resource_def` (`elabQecResourceDef`) in [Spec.lean](Spec.lean).

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.QParamSpecQEC.Pins
```

Both modules are in the default target. Lake does not track the `.qec` file, so after editing it run
`lake env lean FormalRV/QParamSpecQEC/Pins.lean`.
