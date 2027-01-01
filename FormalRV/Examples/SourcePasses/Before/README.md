# Frozen duplicate-formal bug

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

The old compiler accepted `choose(x, x)` even when its call supplied two different
values. The two formals had the same name, so the interface could not identify
which actual value a use of `x` meant. These QPPM/QEC fixtures preserve that output.

Current source admission rejects duplicate formal names before lowering;
[the source-pass regression](../../../../compiler/test/qppm_to_qec/source_passes.ml) checks it.
The former example-specific Lean audit is no longer present. The saved output is
historical evidence of the bug, not a current proof certificate. **Do not regenerate
these fixtures.** See [current outputs](../Current/README.md) for the reproduction path.
