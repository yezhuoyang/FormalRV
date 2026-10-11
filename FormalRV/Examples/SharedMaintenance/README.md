# One extraction implementation for active and idle blocks

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files compile a `[[4,2,2]]` code with an explicitly extracted data block and a second
resident block requiring maintenance. Both call the same `surfaceRound` definition.
The source retains its loops and two static call sites. The compiler tests widths from zero
through one billion without expanding the loops.

Eight small text cases cover 0, 1, 3 and 5 rounds, at 2 and 64 bits/us classical bandwidth.
Decoder latency stays 2,000 ns. Low-bandwidth maintenance batches contain at most two complete
syndrome rounds; the authored active decode stays coupled with its explicit input interval.
Empty loops perform no calls, allocations or decoding.

`Resource.lean` completely certifies both three-round files, including source, capacities,
opaque call boundaries, protocol, SSA and lifetimes. Both have 9 peak qubits. Every admitted
rescheduling requires at least 8 qubits and 12,000 ns. Concrete upper bounds are 55,200 ns
at 2 bits/us and 50,294 ns at 64 bits/us. Written lower bounds are checked separately, and
each compiled schedule witnesses an admitted candidate.

These are finite controls, not universal certificates for arbitrary round counts. Existing
parametric call/loop composition is still required for paper proofs. Compiler-owned record
frames remain distinct during relocation and then call the ordinary helper; no second
extraction contract is needed. Reserved internal names cannot be supplied by source gadgets.
The resource VM validates all eight listings, the two three-round files at 9 qubits and the
same 55,200 ns and 50,294 ns.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SharedMaintenance.Resource
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
