# Explicit release, historical SSA, and local gadget retirement

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Release makes physical capacity available again; it does not permit reuse of an old virtual allocation or record identity. These examples check retirement and history across sequential uses, loops, and calls.

## Current evidence boundary

No Lean module checks the files of this folder.

## Check this example

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

## Independent runtime checks

All times below are nanoseconds and peaks are simultaneously allocated physical qubits.

| Existing SysProg example | Completion | Peak | Retired private names |
| --- | ---: | ---: | ---: |
| SplitBinding/split1000 | 7700 | 5 | 4 |
| SplitBinding/split2000 | 12700 | 5 | 4 |
| SplitBinding/split_serial_decoder | 14300 | 5 | 4 |
| SystemAudit/reuse | 2000 | 4 | 8 |
| SystemAudit/factory | 6000 | 4 | 3 |
| GadgetServices/quantified_nested_fast_prepare | 2000 | 2 | 5 |
| GadgetServices/quantified_nested_gate_limited | 4500 | 2 | 5 |
| GadgetServices/quantified_nested_slow_prepare | 8750 | 2 | 5 |

The three nested fixtures use `(resetNs, gate1qNs)` of `(400,100)`, `(250,900)`, and
`(1750,100)`. Tests additionally instantiate child counts `(0,0)`, `(0,2)`, `(3,2)`, and
`(257,11)`, with shifted epochs. They check the manually calculated completion
`epoch + (left + right) * max(resetNs, gate1qNs)`, peak, retired-name count, and ancilla rate.

Negative tests show why neither lifetime accounting nor SSA alone suffices. The local lifetime
runner permits reopening a freed name, while historical SSA rejects it. A borrowed input must
not be silently classified as private. Uses before preparation finishes or after release are
rejected. Reusing a factory workspace name fails with `SSA_REALLOCATION`; allocating a fresh
name after release reuses the physical capacity successfully. `ftq_vm/test_retirement.py` checks actual text artifacts.

Reproduce the VM suites with:

```text
dune runtest --root ftq_vm/ocaml
python3 -m unittest discover -s ftq_vm -p 'test_*.py'
```

Validation on 2026-09-10: the full VM suite passed 283 tests. No OCaml lowering code was
changed in this increment.

</details>
