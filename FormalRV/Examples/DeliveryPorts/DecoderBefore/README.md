# Frozen malformed decoder inputs

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These saved compiler outputs expose three ways a malformed decoder request lost
its intended input:

| Fixture | Authored half-open band | Old output |
|---|---|---|
| `reversed` | `[3,2)` | `skip` |
| `symbolic_reversed` | `[n+1,n)` | A zero-trip loop for every natural $`n`$ |
| `missing` | No input band | A decoder with no reads |

[The service-port regression](../../../../compiler/test/service_ports.ml) checks
current rejection of malformed requests. The former `ServicePortsAudit.lean` is
no longer present; the frozen outputs are historical bug evidence, not a current
local Lean certificate. **Do not regenerate them.**
