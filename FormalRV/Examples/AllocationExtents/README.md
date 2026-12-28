# AllocationExtents: a preparation stays inside its own allocation

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A `.qec` program allocates physical ancillas in bands. This example shows that the compiler refuses a statement
whose band leaves the allocation it starts in, and that the resource VM cannot find this error in the finished
listing.

All inputs use the one-qubit Surface code `[[1,1,1]]` and two allocations of one ancilla each:

```
alloc ancilla[0,1)
alloc ancilla[10,11)
prepare |+> -> ancilla[0,1)
```

`oversized_legacy.qec` prepares `ancilla[0,2)` instead. Its listing, `oversized_legacy.sysprog`, prepares
physical qubits 0 and 1, and qubit 1 belongs to the other allocation. The resource VM accepts the listing (1,100
ns, 2 qubits), because the physical schedule is valid. The compiler refuses the source.

## The rule

The compiler records the extent of each allocation with its physical base. Preparation and canonical surgery
must stay within the matching allocation.

- Symbolic widths must normalize to identical expressions, or be literal counts in the right order. Any other
  inequality is refused.
- A loop body sees only the allocations it makes itself, and an allocation made under a guard is not available
  after the guard.
- Canonical surgery also needs one carrier qubit, two checks per code round and exactly the matching number of
  output records.

## Three machines, three schedules

The accepted program prepares only the first allocation. Preparation takes 1000 ns.

| Example | Ancilla bandwidth | H duration | Time | Peak qubits |
| --- | --- | --- | --- | --- |
| `parallel` | 2 qubits/us | 100 ns | 1100 ns | 2 |
| `prepare_limited` | 1 qubit/us | 100 ns | 2000 ns | 2 |
| `slow_gate` | 2 qubits/us | 700 ns | 1700 ns | 2 |

At bandwidth 2 the two requests overlap, and the single H follows the first one. At bandwidth 1 the second
request waits for the first and overlaps the H. Every allocation is released after its last use.

## Checks

| File | What it checks |
|---|---|
| [`AllocationExtent.lean`](../../Compile/System/Protocol/AllocationExtent.lean) | The counting, containment, disjointness and refusal rules (`permits_sound`, `excludes_other`, `spill_refused`) |
| [`allocation_extents.ml`](../../../compiler/test/allocation_extents.ml) | 15 compiler controls: short and long surgery bands, a stale base, symbolic widths, a conditional allocation |
| [`allocation_extents.cases`](../../../ftq_vm/ocaml/test/cases/allocation_extents.cases) | The VM on the four listings, and refusals under a smaller machine or a slower gate |
| [`Source.lean`](Source.lean) | The two typed `.qec` inputs, exported by the compiler test |

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
dune exec test/allocation_extents.exe
mkdir -p _scratch/extents
dune exec test/allocation_extents.exe -- --export _scratch/extents ../FormalRV/Examples/PhysicalRanges/fast.sysprog
```

The last command writes the `.qec` and `.sysprog` files of the three accepted examples into the scratch folder,
on the machine of `fast.sysprog` with the values of the table.

The Lean rules are not proved to describe the whole OCaml compiler. The example says nothing about encoded
`|Y+>` preparation or about resources of guarded programs.
