# Guards: quantum branches and resource paths

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A measurement-conditioned program needs two complementary arguments: its branches
must have the right quantum meaning, and **every admitted path** must fit the
machine. Most fixtures here are hand-authored control examples. The `guard_read`
family is emitted by the compiler's guard helper; none represents a full paper.

## Three outcomes, not four

In `branching.sysprog`, measure wire 0. A false result skips the body. A true result
measures wire 1, conditionally applies X to wire 2, then applies H. The paths are

```python
# Control sketch, not literal SysProg syntax.
first = measure_z(0)
if first:
    second = measure_z(1)
    if second:
        X(2)
    H(2)
```

There is one skipped branch and two taken branches. For their unnormalized output
states $`\rho_b`$, successful ideal execution must preserve positivity and weight:

```math
\rho_b\succeq0,\qquad \sum_b\operatorname{tr}(\rho_b)
=\operatorname{tr}(\rho).
```

A guard snapshots its grouped-parity selector on entry.
Re-reading it after a body write would describe a different program.

`calls.sysprog` also tests nested calls and loop offsets: the two H gates start at
350 and 850 ns. A wrapper reserves 200 ns even though its pulse ends after 150 ns.
The last physical event therefore does not by itself determine the caller's
resource reservation.

## The skipped path still pays to read its selector

`guard_read.sysprog` makes selector cost explicit. Measurements finish at 1000
and 2000 ns; decoding runs during [2000,4000); a targetless frame service reads the
selector during [4000,4500). Only then may the guard body start.

| Path | Selector service | Completion | Peak |
|---|---|---:|---:|
| Skipped | One bit over 500 ns | 4500 ns | 2 qubits |
| Taken | Same read, then a further decode | 6500 ns | 2 qubits |

The read requires $`\lceil1000/500\rceil=2`$ bits/us on **both** paths.

## Current boundaries and checks

The normal VM execution paths reject retained guards. The separate bounded
[guard-path auditor](../../../ftq_vm/guard_paths.py) enumerates dynamic syntactic
choices and checks each expanded path, guard dependencies, and fixed call
interfaces. It has path/operation limits and is not a Lean theorem or a quantum
simulator.

From the repository root:

```powershell
python3 -m unittest ftq_vm.test_guarded_instrument
python3 -m ftq_vm.guard_paths FormalRV/Examples/GuardedInstrument/guard_read.sysprog
```
