# ContractedExtraction: a syndrome measurement with a stated price

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The stabilizers of a code say what to measure. They do not say how many workspace qubits, flag records or
services a fault-tolerant measurement needs. Here an *extraction contract* states these costs, and the compiler
charges them.

[`Direct.qec`](Direct.qec) measures the syndrome of one Steane block, `r` rounds:

```
program[LogicData: 1, c: 0, ancilla: r*8] (Steane[1] LogicData):
  extract LogicData[0][0] rounds=r using ancilla[0,r*8) -> syndrome[0,r*7)
  decode rounds=r syndrome[0,r*7)
```

The contract is an illustration, not a known protocol. It asks for at least two rounds, each with eight
workspace qubits, seven records and at least 100 ns. The Steane code has six checks; the seventh record could be
a flag. The listing [`Direct.sysprog`](Direct.sysprog) prints the extraction as one `idle_extract` instruction:

```
@0 ns  request_ancilla  count=r*8  ancilla[0]
@20 ns  idle_extract  patches=1  rounds=r  data[0:6], ancilla[1 - r*8:r*8 - 1]  -> syndrome[1 - r*7:r*7 - 1]
@(r - 1 + 1)*128 + 20 ns  syndrome[1 - r*7:r*7 - 1] -> decode_syndrome  rounds=r
@(r - 1 + 1)*128 + 60 ns  release_ancilla  count=r*8  ancilla[0]
```

## The cost by hand, for two rounds

| Quantity | Value |
|---|---:|
| Peak qubits | 7 data + 2 × 8 workspace = **23** |
| Records sent to the decoder | 2 × 7 = **14 bits** |
| Extraction | 2 × 128 = 256 ns, above the 200 ns of the contract |
| Allocation, decode | 20 ns, 40 ns |
| Final release | 20 + 256 + 40 = **316 ns** |
| Gates, factories, decoders | 3, 1, 2 + 1 = 3 |
| Classical, routing, ancilla bandwidth | 14 bits in 40 ns = 350 bits/us, 5 qubits/us, 16 qubits in 20 ns = 800 qubits/us |

The contract reserves 3 gate slots, 1 factory, 2 decoders and 5 qubits/us of routing for the extraction; the
final decode needs one more decoder. The workspace stays reserved until its release.

[`AddressedLimited.sysprog`](AddressedLimited.sysprog) adds the time to send records: 21 bits at 500 bits/us
take 42 ns (`input_ns=42 ns`), and the decode follows for 40 ns.

## Check

From the repository root:

```sh
cd compiler
mkdir -p _scratch/extraction
dune exec test/contracted_extraction.exe -- --export _scratch/extraction
```

[`contracted_extraction.ml`](../../../compiler/test/contracted_extraction.ml) refuses, among others, fewer than
two rounds, a missing decode, a smaller workspace and a round time below the contract. With `--export` it writes
`Direct.qec` and `Direct.sysprog`, equal to the stored files, and the source as Lean data.

The two listings do not state a complete machine, so the resource VM refuses them (`MACHINE`). The table above
is a hand calculation, not a verdict. [AddressedSource.lean](AddressedSource.lean) and
[MaintenanceSource.lean](MaintenanceSource.lean) are compiler data in Lean, not proofs. They say nothing about
the syndrome under noise.
