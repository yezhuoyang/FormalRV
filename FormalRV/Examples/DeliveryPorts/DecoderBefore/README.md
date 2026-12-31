# Frozen malformed decoder inputs

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These saved compiler outputs expose three ways a malformed decoder request lost
its intended input:

| Fixture | Authored half-open band | Old output |
|---|---|---|
| `reversed` | `[3,2)` | `skip` |
| `symbolic_reversed` | `[n+1,n)` | A zero-trip loop for every natural $`n`$ |
| `missing` | No input band | A decoder with no reads |

[The refusal test](../../../../compiler/test/qppm_to_qec/qec_refusals.ml) checks that the compiler refuses a
decoder without records. The listings are stored wrong files on purpose. **Do not regenerate them.**
