# System: physical identities, clocks and finite services

The system representation makes allocations, operations, readout, decoding and service reservations explicit. The file reader and admission proofs are separate layers.

## A small example

Two 1 µs jobs can share one service when scheduled on $`[0,1)`$ and $`[1,2)`$ µs. If both start at zero, the required capacity is two. Average throughput alone misses that conflict.

See [the VM guide](../../ftq_vm/README.md) for all instructions, [the reader](../QParamSys/README.md), and [resource certificates](../QParamSpecSys/README.md).

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [SysProg.lean](SysProg.lean)
- [Machine.lean](Machine.lean)
- [VM.lean](VM.lean)
- [Schedule.lean](Schedule.lean)
- [Compile.lean](Compile.lean)
- [PhysicalLowering.lean](PhysicalLowering.lean)
- [PPMBridge.lean](PPMBridge.lean)
- [PPMListing.lean](PPMListing.lean)
- [RecordBands.lean](RecordBands.lean)
