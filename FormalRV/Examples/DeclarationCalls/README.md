# DeclarationCalls: how many addresses a program with calls declares

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The header of a listing declares the size of each register, for example `ancilla: 14`. For a call, the compiler
takes the declaration of the called gadget and replaces its parameters by the arguments, all at once. Here
`prepare` is called twice:

```
gadget prepare[data: 0, ancilla: rv_pabase + width, c: 0, syndrome: 0](rv_pabase, width, unused) spans 1000 ns:
  @0 ns  request_ancilla  count=width  ancilla[rv_pabase + (1 - width):rv_pabase + (width - 1)]
  @1000 ns  release_ancilla  count=width  ancilla[rv_pabase + (1 - width):rv_pabase + (width - 1)]

program[data: 0, ancilla: 14, c: 0, syndrome: 0]:
  @0 ns  call prepare(0, 2, 99)
  @0 ns  call prepare(10, 4, 77)
```

The calls need `0 + 2` and `10 + 4` addresses, so the program declares 14. This counts addresses, not qubits in
use: the calls hold 2 and 4 qubits. An unknown or ambiguous gadget, a duplicate parameter name and a wrong
number of arguments are errors.

## Four machines

| Listing | Machine qubits | Ancilla bandwidth | Preparation | Calls start | Peak qubits | Completion |
|---|---:|---:|---:|---|---:|---:|
| `parallel` | 8 | 8 qubits/us | 1000 ns | 0, 0 ns | 6 | 1000 ns |
| `qubits_limited` | 4 | 8 qubits/us | 1000 ns | 0, 1000 ns | 4 | 2000 ns |
| `bandwidth_limited` | 8 | 6 qubits/us | 1000 ns | 0, 1000 ns | 4 | 2000 ns |
| `slower` | 8 | 4 qubits/us | 2000 ns | 0, 0 ns | 6 | 2000 ns |

- **Qubits.** Together the calls hold 2 + 4 = 6 qubits. A machine with four runs them one after the other.
- **Bandwidth.** Every call reserves what the contract of `prepare` states, and that is written for four qubits.
  At 1000 ns this is 4 qubits/us for each call, so two calls need 8. The requests alone would need 2 + 4 = 6,
  but a machine with 6 still runs them in sequence. At 2000 ns each call reserves 2 qubits/us, and both fit in
  4.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/calls
dune exec test/declaration_calls.exe -- --export _scratch/calls ../FormalRV/Examples/PhysicalRanges/fast.sysprog
```

- [`declaration_calls.cases`](../../../ftq_vm/ocaml/test/cases/declaration_calls.cases) validates the table. It
  refuses a missing argument (`ARITY`), a header with 13 addresses (`REGISTER_BOUNDS`) and two calls with
  overlapping addresses (`DOUBLE_ALLOCATION`).
- [`declaration_calls.ml`](../../../compiler/test/declaration_calls.ml) tests the substitution and its errors,
  and writes the four listings into the scratch folder. It starts from gadgets of the physical layer, not from a
  `.qec` program.
- [DeclarationCall.lean](../../Compile/Lowering/Calls/DeclarationCall.lean) proves that the substituted
  declaration has the same value for the caller as the declaration of the gadget with its parameters bound
  (`instantiated_eval`). A bound that holds inside the gadget therefore holds for the caller (`covers_local`).
  That a gadget keeps to its own declaration must be proved separately. [`Bindings.lean`](Bindings.lean) holds
  the compiler's values as Lean data.
