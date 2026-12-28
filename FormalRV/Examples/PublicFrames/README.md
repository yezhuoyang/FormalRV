# PublicFrames: one gadget called at two addresses

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A gadget's own qubits and records start at base addresses that the caller passes as arguments. The program calls `probe`
twice with different bases. From `parallel.sysprog`:

```
gadget probe[data: 0, ancilla: rv_pabase + 2, c: rv_synbase, syndrome: rv_synbase + 2](rv_synbase, unused, rv_pabase) spans 2000 ns:
  @0 ns  request_ancilla  count=2  ancilla[rv_pabase:rv_pabase + 1]
  @1000 ns  route  ancilla[rv_pabase:rv_pabase + 1]
  @1500 ns  CNOT  ancilla[rv_pabase:rv_pabase + 1]
  @1700 ns  measure  basis=Z  ancilla[rv_pabase]  -> syndrome[rv_synbase]
  @1700 ns  measure  basis=Z  ancilla[rv_pabase + 1]  -> syndrome[rv_synbase + 1]
  @1800 ns  syndrome[rv_synbase:rv_synbase + 1] -> decode_syndrome  rounds=1
  @1800 ns  release_ancilla  count=2  ancilla[rv_pabase:rv_pabase + 1]

program[data: 0, ancilla: 12, c: 20, syndrome: 22]:
  @0 ns  call probe(0, 99, 0)
  @0 ns  call probe(20, 77, 10)
```

The calls use ancillas `{0, 1}` and `{10, 11}` and syndrome records `{0, 1}` and `{20, 21}`. The parameter order is
deliberately mixed, with an unused parameter in the middle. `ancilla: 12` declares names, not qubits: at most four are
live at a time.

| Listing | Decoders | Decoder latency | Call starts | Completion | Peak qubits |
|---|---:|---:|---|---:|---:|
| `parallel` | 2 | 200 ns | 0, 0 ns | 2,000 ns | 4 |
| `decoder_limited` | 1 | 200 ns | 0, 2,000 ns | 4,000 ns | 2 |
| `slow_decoder` | 2 | 700 ns | 0, 0 ns | 2,500 ns | 4 |

A call reserves the resources of its `spec` for its whole span: 2 qubits, 1 gate, 1 decoder, 20 classical bits/us (two
measurements in 100 ns), 4 routed qubits/us and 2 prepared qubits/us. Two calls at once need twice as much. With one
decoder they therefore run one after the other, although their bodies could overlap further.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-public_frames)
dune runtest --root ftq_vm/ocaml
```

`compiler/test/public_frames.ml` builds the gadget, runs the passes that assign addresses, declarations and start times,
and checks the shifted addresses of all operand and record kinds. `ftq_vm/ocaml/test/cases/public_frames.cases` runs the
listings and changed copies of `parallel`:

| Change | Verdict |
|---|---|
| One qubit, decoder, gate slot or unit of a bandwidth less | `CAPACITY_NOT_ADMITTED` |
| A longer preparation, route, gate or measurement | `QUBIT_BUSY` |
| A slower decoder | `CALL_SPAN` |
| Both calls on ancillas 0 and 1 | `DOUBLE_ALLOCATION` |
| Both calls on syndromes 0 and 1 | `RECORD_REWRITTEN` |
| No allocation, no release | `USE_BEFORE_ALLOCATION`, `ANCILLA_LEAK` |
| No `route`, no `decode_syndrome` | validated, counted in `protocol_findings` |

[`PublicFrame.lean`](../../Compile/System/Physical/PublicFrame.lean) proves that shifting each register by its own
offset preserves memory use (`memory_execution`), protocol order (`protocol_execution`), service load (`services`) and
the uniqueness of allocated and recorded names (`allocation_ssa_iff`, `record_ssa_iff`), for every trace and all
parameter values. It is a theorem about the shift, not about the OCaml code that applies it. No Lean module checks the
files of this folder.

To write the listings again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/public-frames
(cd compiler && dune exec test/public_frames.exe -- --export _scratch/public-frames ../FormalRV/Examples/PhysicalRanges/fast.sysprog)
```

[PublicCalls](../PublicCalls/README.md) puts the same gadget into a loop of a second gadget.
