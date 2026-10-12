# Symbolic resource certificate checkpoint

`symbolic_prepare.sysprog` declares a one-qubit machine with ancilla bandwidth 1 qubit/us,
preparation latency 1000 ns, and one-qubit gate latency 100 ns. A gadget requests one ancilla,
applies H after preparation, and releases it at 1100 ns. Trip `i` uses ancilla address `i` and
starts at `1100*i`. The program declares ancilla namespace width `n`; this is not `n` live qubits.
Every gadget profile and the program budget have explicit units.

No Lean module checks the files of this folder.

## Independent audit

`ftq_vm/test_symbolic_prepare.py` checks 0, 1, 2, 3, 10 and 1000 calls against hand calculations,
plus mutations for missing release, early use, inadequate ancilla bandwidth, overlapping calls,
and an insufficient program time budget.
