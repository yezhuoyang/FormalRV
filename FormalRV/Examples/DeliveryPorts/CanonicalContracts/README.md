# One factory contract, four representations

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

A factory contract must drive admission, workspace allocation, scheduling, and
printed output consistently. These four Steane T fixtures vary only:

| Output | Change |
|---|---|
| `canonical_0.sysprog` | Original field order |
| `canonical_1.sysprog` | Reversed field order |
| `canonical_2.sysprog` | Workspace set to 17 qubits |
| `canonical_3.sysprog` | Internal gate demand set to 13 |

[CanonicalContractAudit.lean](../CanonicalContractAudit.lean) checks these actual
fields and the discrepancies in the frozen [older outputs](../ContractBefore/README.md).
For `full_injection.sysprog`, it checks contract presence and values; that claim
is not a whole-program resource or quantum certificate.

To produce fresh comparison files, run from `compiler/`:

```powershell
New-Item -ItemType Directory -Force _scratch/factory-review | Out-Null
dune exec test/factory_representation.exe -- --export _scratch/factory-review
dune exec test/system_injection.exe -- --write-fixture _scratch/factory-review/full_injection.sysprog _scratch/factory-review/InjectionSource.lean
```

The second command follows the public rotation → QPPM → QEC → SysProg path,
including correction control. Its generated source describes that output and
requires a separate proof consumer.
