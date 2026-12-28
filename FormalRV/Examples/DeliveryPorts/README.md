# DeliveryPorts: where a factory puts its magic states

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A program reserves encoded ancilla blocks and asks a factory to fill them with magic states. Each block is here
a Steane [[7,1,3]] block of seven qubits. In QEC code:

```
alloc LogicalAncilla[0,2)
2 magic |T> -> LogicalAncilla[0,2)
```

A `|T>` state fills one block and a `|CCZ>` state three. The compiler checks that the destination has exactly
`draws × blocks per state` blocks and that all of them lie in the allocation. For an extraction it checks in the
same way that the bands for the syndrome have `targets × rounds × checks` entries. Counts may contain
parameters.

## The schedules by hand

`t_parallel.sysprog` has two factories, each with two workspace qubits:

```
@0 ns  request_ancilla  count=14  ancilla[0:13]
@1000 ns  ancilla[0:6] request_magic  state=|T>  with ancilla[14:15]
@1000 ns  ancilla[7:13] request_magic  state=|T>  with ancilla[16:17]
@1500 ns  release_ancilla  count=2  ancilla[14:15]
@1500 ns  release_ancilla  count=2  ancilla[16:17]
@1500 ns  release_ancilla  count=14  ancilla[0:13]
```

| Example | States | Reset | Preparation bandwidth | Factory latency | Factories | Time | Peak |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `t_serial` | 2 T | 1000 ns | 14 qubits/us | 500 ns | 1 | 2000 ns | 16 qubits |
| `t_parallel` | 2 T | 1000 ns | 14 qubits/us | 500 ns | 2 | 1500 ns | 18 qubits |
| `t_slow_prepare` | 2 T | 2000 ns | 7 qubits/us | 500 ns | 1 | 3000 ns | 16 qubits |
| `t_slow_factory` | 2 T | 1000 ns | 14 qubits/us | 1000 ns | 1 | 3000 ns | 16 qubits |
| `ccz_serial` | 2 CCZ | 1000 ns | 42 qubits/us | 500 ns | 1 | 2000 ns | 44 qubits |

- **Peak.** Two T states take 2 × 7 = 14 output qubits, two CCZ states 2 × 21 = 42. Every delivery in progress
  adds two workspace qubits, which return to the machine when the delivery ends. The outputs stay until the last
  one is ready.
- **Time.** One reset for the whole batch, then the deliveries: one after the other with one factory, at the
  same time with two.

The two workspace qubits are a number chosen for this example, not an estimate for a real factory. The programs
release the states without using them.

## Check

From the repository root:

```sh
lake build FormalRV.Examples.DeliveryPorts.Resources
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/delivery
dune exec test/logical_delivery_extents.exe -- --export _scratch/delivery \
  ../FormalRV/Examples/PhysicalRanges/fast.sysprog
```

- [Resources.lean](Resources.lean) proves the times and peaks of the table (`exact_resources`), that the `.qec`
  texts are the typed compiler inputs in [Source.lean](Source.lean) (`t_source_text`, `ccz_source_text`), that
  outputs lie in the allocation and do not overlap (`output_ownership`, `output_separation`), and that every
  workspace is returned (`t_factory_workspaces_returned`, `ccz_factory_workspaces_returned`). For any batch size
  and code width, the rule is proved in
  [SystemDeliveryPorts.lean](../../Compile/System/Protocol/SystemDeliveryPorts.lean).
- [LatencyAudit.lean](LatencyAudit.lean) proves that both programs are refused when the machine allows 100 ns
  for a factory that needs 500 ns. [`factory_latency.ml`](../../../compiler/test/factory_latency.ml) tests the
  same rule in the compiler.
- [`delivery_ports.cases`](../../../ftq_vm/ocaml/test/cases/delivery_ports.cases) validates the table. It
  refuses missing factories, workspace, bandwidth and other services (`CAPACITY_NOT_ADMITTED`), a contract with
  a longer latency than the schedule (`QUBIT_BUSY`), and a workspace that is not released (`ANCILLA_LEAK`).
- The export writes the five programs into the scratch folder.
  [`extraction_extents.ml`](../../../compiler/test/extraction_extents.ml) tests the rule for extraction.

These checks concern addresses, time and capacity. That the factory produces the right quantum state is an
assumption.

## Folders

| Folder | Content |
|---|---|
| [CanonicalContracts](CanonicalContracts/README.md) | One factory contract in four spellings, and a full injection program |
| [ContractBefore](ContractBefore/README.md) | Printed factory contracts that contradict their source |
| [DecoderBefore](DecoderBefore/README.md) | Decoder requests without a proper input band |
| [FactoryBefore](FactoryBefore/README.md) | Factories that do not cover the state they deliver |

The last three hold wrong files on purpose. [CanonicalContractAudit.lean](CanonicalContractAudit.lean) compares
the contracts of the first two folders.
