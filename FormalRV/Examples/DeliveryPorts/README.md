# Batched encoded delivery ports

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Rules2 now retains a bounded capability for each physical or logical allocation. Logical
capacities count encoded blocks; physical bases count qubits. An interior logical-block binding
retains the remaining capacity of its original allocation. Empty logical allocations cannot
license encoded preparation or logical operands. Guard joins and loop scopes retain the same
capability discipline as the physical-band path.

A magic destination must contain exactly `draw_count * blocks_per_state` logical blocks:
T uses one block per draw; CCZ uses three. Its complete extent must fit the original allocation.
Extraction additionally requires the authored syndrome and optional workspace bands to match
`distinct_parent_count * rounds * checks_per_code`. It cannot silently truncate or enlarge either
band. Constant coefficients are oriented using the existing sum normalizer, so `6*rounds` and
`rounds*6` are accepted without testing a particular value of `rounds`.

`SystemDeliveryPorts.lean` proves size, containment, disjointness, uniqueness and complete
coverage for arbitrary batch counts, source expressions and code widths. These rules do not
expand a paper-sized batch. `AllocationExtent.normalizedFits_sound` proves the normalization
used by the local Lean checker preserves its capacity conclusion.

## Concrete compiled examples

All examples use the explicit Steane [[7,1,3]] source code. The factory workspace is an illustrative
2-qubit implementation assumption per active job, declared separately from machine supply.
These small numbers are test inputs, not proposed physical estimates for a research paper.

| Example | State draws | Reset | Preparation bandwidth | Factory latency | Slots | Time | Peak |
| --- | --- | --- | --- | --- | --- | --- | --- |
| t_serial | 2 T | 1000 ns | 14 qubits/us | 500 ns | 1 | 2000 ns | 16 qubits |
| t_parallel | 2 T | 1000 ns | 14 qubits/us | 500 ns | 2 | 1500 ns | 18 qubits |
| t_slow_prepare | 2 T | 2000 ns | 7 qubits/us | 500 ns | 1 | 3000 ns | 16 qubits |
| t_slow_factory | 2 T | 1000 ns | 14 qubits/us | 1000 ns | 1 | 3000 ns | 16 qubits |
| ccz_serial | 2 CCZ | 1000 ns | 42 qubits/us | 500 ns | 1 | 2000 ns | 44 qubits |

One allocation opens the whole output batch. Each delivery has distinct workspace, released at
that delivery's completion; the output allocation is released after the final draw. Serial T
therefore retains 14 output qubits plus 2 workspace qubits. Parallel T uses two such workspaces.
CCZ has two disjoint 21-qubit output ports, not two physical qubits or two single-code-block ports.

The hand upper bounds are authored in every program specification. All five files have complete
canonical Lean resource certificates and independent VM executions. The source text is bound to
exported typed QEC inputs. Lean also checks exact allocation and delivery ports, state tags,
complete instruction-kind coverage, and actual workspace release instructions.

`Bounds.parallel_optimal` proves that the 1500 ns two-factory schedule meets a lower bound from
the actual allocation-to-delivery dependency. It quantifies over source-order-preserving legal
retimings, not the printed times. A separate work theorem quantifies over independently
resource-certified schedules and proves `1000 <= factory_slots * completion_ns`. This work floor
alone is not a tight bound for the serial examples.

## Audit and reproduction

- Compiler controls: `logical_delivery_extents.ml` and `extraction_extents.ml`, including symbolic
  counts, interior suffixes, alias deduplication, short/long destinations and empty allocations.
- `factory_latency.ml` reproduces native acceptance of a 100 ns request against a 500 ns
  factory contract, then checks rejection after the fix. Equal and longer holds still work.
  `LatencyAudit.lean` checks the same corruption against these actual T and CCZ files;
  `FactoryAdmission.insufficient_hold_refused` covers arbitrary operations and contracts.
- VM controls: `ftq_vm/test_delivery_ports.py` checks all factory service axes, workspace capacity,
  factory count, ancilla bandwidth, minimum factory latency and missing workspace release.
- `VM_AUDIT.json` hashes every actual QEC/system file and records simulated ports and resources.

From `compiler`, run the `test/logical_delivery_extents.exe` Dune executable with
`--export ../FormalRV/Examples/DeliveryPorts ../FormalRV/Examples/PhysicalRanges/fast.sysprog`.
From the repository root, build `FormalRV.Examples.DeliveryPorts.Bounds` with Lake, run
`python -m unittest ftq_vm.test_delivery_ports`, and run
`python scripts/vm_audits/audit_delivery_ports.py FormalRV/Examples/DeliveryPorts/VM_AUDIT.json`.

The tests prepare and subsequently discard factory outputs; they do not perform a magic-state
injection. A factory's encoded output state remains a separate quantum implementation contract.
These local port/resource proofs and compiler checks do not establish universal QEC quantum
correctness, universal SSA generation, full OCaml-normalizer refinement, or guarded resource
admission. The encoded Y+ gate synthesizer still needs its source-linked quantum proof.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.DeliveryPorts.Resources
python -m unittest ftq_vm.test_delivery_ports
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
