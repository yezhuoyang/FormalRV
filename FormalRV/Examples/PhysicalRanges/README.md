# PhysicalRanges: prepare and release a counted range of qubits

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The `.qec` statement `alloc ancilla[0,n)` becomes one request for `n` qubits; the compiler adds the release. For
`slow.qec`, `n=4`:

```
@0 ns  request_ancilla  count=4  ancilla[0:3]
@2000 ns  release_ancilla  count=4  ancilla[0:3]
```

All `n` qubits count from the start of the preparation, and the request reserves `ceil(1000 * n / reset_ns)`
qubits/us.

| Program | `n` | Preparation | Bandwidth of the machine | Peak qubits | Completion |
|---|---:|---:|---:|---:|---:|
| `empty` | 0 | 1,000 ns | 4 qubits/us | 0 | 0 ns |
| `single` | 1 | 1,000 ns | 1 qubit/us | 1 | 1,000 ns |
| `fast` | 4 | 1,000 ns | 4 qubits/us | 4 | 1,000 ns |
| `slow` | 4 | 2,000 ns | 2 qubits/us | 4 | 2,000 ns |

The listing of `empty` has no request: a request for zero qubits is refused.

## A factory workspace in two pieces

In `split_factory.sysprog` a magic factory uses two separate ranges, two and three qubits:

```
@0 ns  request_ancilla  count=1  ancilla[0]
@1000 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:2], ancilla[7:9]
@6000 ns  release_ancilla  count=3  ancilla[7:9]
@6000 ns  release_ancilla  count=2  ancilla[1:2]
@6000 ns  release_ancilla  count=1  ancilla[0]
```

The output is prepared in 1,000 ns and the factory runs for 5,000 ns, so the program ends at 6,000 ns with a
peak of 1 + 5 = 6 qubits, although ten names are declared. The compiler test starts from a system program
without the releases and adds one per range. That the factory needs five qubits and 5,000 ns is an assumption,
its contract.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
(cd compiler && dune build @test/runtest-physical_ranges)
lake build FormalRV.Compile.System.Protocol.SystemSites
```

`ftq_vm/ocaml/test/cases/physical_ranges.cases` validates the five listings and refuses these changes:

| Change | Refusal |
|---|---|
| One qubit or one qubit/us less, or no factory | `CAPACITY_NOT_ADMITTED` |
| Release 1 ns before the preparation ends | `QUBIT_BUSY` |
| A release left out | `ANCILLA_LEAK` |
| `count=4` with a range of three qubits, or with an empty range | `ALLOCATION_SHAPE` |
| Three ancilla names declared, four used | `REGISTER_BOUNDS` |
| Budget 1 ns too short | `PROGRAM_BUDGET` |

[`SystemSites.lean`](../../Compile/System/Protocol/SystemSites.lean) proves for all parameter values that a
range names exactly its `count` different qubits (`encode_keys`, `encode_length`, `encode_unique`), that request
and release name the same ones (`allocated_keys`, `released_keys`), and that ranges one after the other are
disjoint (`disjoint_spans`). It does not cover the lowering in OCaml, and no Lean module reads the listings of
this folder.

To write the files again, give the test program a scratch folder and a listing whose machine it starts from:

```sh
mkdir -p compiler/_scratch/physical-ranges
(cd compiler && dune exec test/physical_ranges.exe -- --export _scratch/physical-ranges ../FormalRV/Examples/GuardedInstrument/branching.sysprog)
```
