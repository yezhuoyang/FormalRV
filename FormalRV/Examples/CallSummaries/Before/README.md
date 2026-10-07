# Frozen mixed call-interface collisions

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Captured from actual `Rules1.compile` before the call-summary refactor, with no gadget
refusals. All three sources declare one gadget `use` and supply one argument. The generated
QEC declaration duplicates that scalar formal with a generated typed family formal.

`data_family` and `ancilla_family` use the default `LogicData` data-family configuration.
`custom_family` uses `Rules1.compile ~fam:"width"`; that configuration is not written in QPPM.
The selected code is Steane in all three cases. The source formals are respectively
`LogicData`, `LogicalAncilla`, and `width`.

These are negative controls and must not be regenerated. The native regression now refuses
all three before lowering-plan callbacks; the Lean audit checks the same interface collisions.
