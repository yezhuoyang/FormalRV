# Frozen invalid factory footprints

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These are saved outputs of the old QPPM → QEC → SysProg compiler, before factory
output and workspace validation. For Steane-encoded outputs:

| Fixture | Requested physical output | Declared factory output | Workspace |
|---|---:|---:|---:|
| `t_wrong_output` | 7 | 1 | 2 |
| `ccz_wrong_output` | 21 | 7 | 2 |
| `t_zero_workspace` | 7 | 7 | 0 |

A factory must cover the whole delivered encoded state and provide its declared
workspace. [The current compiler regression](../../../../compiler/test/factory_output.ml)
checks refusal of these invalid contracts. The former `FactoryAudit.lean` is no
longer present, so these saved artifacts do not provide a current local Lean
certificate. Positive examples live in [DeliveryPorts](../README.md).

**Do not regenerate these historical negative controls.**
