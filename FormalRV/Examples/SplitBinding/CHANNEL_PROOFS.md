# Scheduled quantum operations and explicit release

## Actual compiled slice

The independent `ftq_vm/test_channel_schedule.py` checks the actual slice on a dense complex
entangled input for all three machines. It compares all four retained syndrome branches and
their total probability, rejects an intentionally wrong shared-wire swap, checks resets
against CNOT/CZ/CY, and checks release across a local reset/readout gadget. The release test
actually removes the discarded coordinate.

| Machine profile | VM peak | VM finish |
|---|---:|---:|
| split1000 | 5 qubits | 7,700 ns |
| split2000 | 5 qubits | 12,700 ns |
| split_serial_decoder | 5 qubits | 14,300 ns |

`ftq_vm/test_channel_schedule.py` checks whole-machine admission, slice occurrence IDs,
and each retained branch comparison.

## Validation and remaining boundary

All 279 independent VM tests pass. Reproduce with:

```text
python -m unittest discover -s ftq_vm -p "test_*.py"
dune runtest --root ftq_vm/ocaml
```
