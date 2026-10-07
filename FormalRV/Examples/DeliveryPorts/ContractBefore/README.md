# Frozen inconsistent factory contracts

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

The old compiler kept independently editable factory fields, workspace size, and
printed declaration. These outputs show why that was unsafe:

| Fixture | Authored gate demand | Printed contract |
|---|---:|---|
| `changed_services.sysprog` | 9 | Gate demand changed to 0 |
| `omitted.sysprog` | 9 | Factory declaration missing |

[CanonicalContractAudit.lean](../CanonicalContractAudit.lean) checks the original
and emitted fields. The current abstract factory type derives these views from
one contract; see [current examples](../CanonicalContracts/README.md).

**Do not regenerate these negative controls.** The old capture mode has been
removed because the current public API cannot express those inconsistent records.
