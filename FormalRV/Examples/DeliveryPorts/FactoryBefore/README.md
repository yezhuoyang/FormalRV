# Frozen invalid factory footprints

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These listings contain factories that do not cover the state they deliver. For Steane-encoded outputs:

| Fixture | Requested physical output | Declared factory output | Workspace |
|---|---:|---:|---:|
| `t_wrong_output` | 7 | 1 | 2 |
| `ccz_wrong_output` | 21 | 7 | 2 |
| `t_zero_workspace` | 7 | 7 | 0 |

A factory must cover the whole delivered encoded state and provide its declared
workspace. [The refusal test](../../../../compiler/test/qppm_to_qec/qec_refusals.ml)
checks that the compiler refuses these invalid contracts. Positive examples live in
[DeliveryPorts](../README.md).

**Do not regenerate these negative controls.**
