# Frozen rejected native outputs

These files were captured from the production OCaml `Rules1.compile` → `Rules2.compile`
pipeline before factory output/workspace admission was fixed. Do not regenerate them.
The source for each case is `code steane`, `program[q: 0, c: 0]:`, then
`prepare |T> -> ancilla[0]` or `prepare |CCZ> -> ancilla[0]`.

| File | Actual requested physical output | Declared factory output | Workspace |
| --- | ---: | ---: | ---: |
| t_wrong_output | 7 | 1 | 2 |
| ccz_wrong_output | 21 | 7 | 2 |
| t_zero_workspace | 7 | 7 | 0 |

The `.qec` companions are the actual R1 outputs. The `.sysprog` files are actual R2 outputs,
not handwritten corruptions. `compiler/test/factory_output.ml --before DIRECTORY` was the
capture command on the old compiler; the fixed compiler refuses those cases.
`FactoryAudit.lean` reads the frozen system files with the ordinary parser and checks their
footprints and refusal using `VerifiedResources.factoryFits`. It does not claim complete
resource certification for these invalid files. Positive controls use the existing authored
T/CCZ DeliveryPorts examples.
