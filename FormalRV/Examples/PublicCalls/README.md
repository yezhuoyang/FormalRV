# PublicCalls: a gadget that calls another in a loop

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The gadget `probe` of [PublicFrames](../PublicFrames/README.md) prepares two ancillas, routes them, applies a `CNOT`,
measures, decodes and releases, in 2,000 ns. Here a `wrapper` calls it twice in a loop, and the program calls the
wrapper twice. From `parallel.sysprog`:

```
gadget wrapper[data: 0, ancilla: rv_pabase + 4, c: rv_synbase + 2, syndrome: rv_synbase + 4](unused, rv_pabase, rv_synbase) spans 4000 ns:
  for 0 <= i < 2 every 2000 ns:
    @0 ns  call probe(rv_synbase + i*2, 99, rv_pabase + i*2)

program[data: 0, ancilla: 14, c: 22, syndrome: 24]:
  @0 ns  call wrapper(99, 0, 0)
  @0 ns  call wrapper(77, 10, 20)
```

Each argument is an address inside the caller's frame, so the ancillas of the four `probe` calls start at 0, 2, 10 and
12. A wrapper uses four ancilla names, but two qubits at a time.

| Listing | Decoders | Decoder latency | Wrapper starts | Completion | Peak qubits |
|---|---:|---:|---|---:|---:|
| `parallel` | 2 | 200 ns | 0, 0 ns | 4,000 ns | 4 |
| `decoder_limited` | 1 | 200 ns | 0, 4,000 ns | 8,000 ns | 2 |
| `slow_decoder` | 2 | 700 ns | 0, 0 ns | 5,000 ns | 4 |

The program reserves the resources in the `spec` of each wrapper for the wrapper's whole span and does not add those of
the calls inside. With one decoder the wrappers therefore run one after the other.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-public_calls)
dune runtest --root ftq_vm/ocaml
lake build FormalRV.Examples.PublicCalls.Resources
```

- `compiler/test/public_calls.ml` checks how the compiler shifts the arguments of a call. It must refuse wrong argument
  counts, wrong signatures of the built-in helper gadgets, duplicate parameters, and calls to unknown or ambiguous
  gadgets.
- [`Resources.lean`](Resources.lean) certifies the three listings and proves the peaks and completions of the table
  (`parallel_exact`, `decoder_limited_exact`, `slow_decoder_exact`) and the four reserved qubits of `parallel`
  (`wrapper_reserved_peak`).
- `ftq_vm/ocaml/test/cases/public_calls.cases` changes `parallel`:

| Change | Refusal |
|---|---|
| `probe` gets the record address `i*2`, without the wrapper's base | `RECORD_NOT_READY` |
| `probe` gets the ancilla address `i*2`, without the wrapper's base | `DOUBLE_ALLOCATION` |
| Both iterations use the same ancilla names | `LOOP_PRIVATE_ALIAS` |
| `probe` gets two arguments | `ARITY` |
| One decoder or one unit of a bandwidth less | `CAPACITY_NOT_ADMITTED` |
| The wrapper declares 21 classical bits/us although its calls need 20 | `CAPACITY_NOT_ADMITTED` |

The last row shows that a caller pays for what the wrapper declares.

[`Arguments.lean`](Arguments.lean) holds four argument lists before and after the shift, written by the compiler test;
no theorem uses it. [`PublicCall.lean`](../../Compile/Lowering/Calls/PublicCall.lean) defines the shift (`rebase`) and
proves for every caller valuation that a shifted argument has the value of the argument plus its offset
(`accepted_variable`), and that substituting the arguments into an expression preserves its value (`expression_eval`).
These theorems are about the Lean definition, not about the OCaml code.

To write the generated files again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/public-calls
(cd compiler && dune exec test/public_frames.exe -- --export-nested _scratch/public-calls ../FormalRV/Examples/PhysicalRanges/fast.sysprog)
(cd compiler && dune exec test/public_calls.exe -- --export _scratch/public-calls)
```
