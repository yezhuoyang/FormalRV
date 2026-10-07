# Explicit FTQVM specifications

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Start with `space_efficient.sysprog` or `time_efficient.sysprog`. Each listing contains a
`machine { ... }` declaration, separate named gadget budgets, a whole-program budget and a
factory implementation contract. QParamSys reads the instructions; QParamSpecSys reads and
checks their resource contracts. The machine is an input, never inferred from the program's demand.

These are small, hand-authored reference programs. They are not compiler exports, RSA benchmarks,
or reproductions of published estimates. They make the specification interface visible before
applying these profiles to the larger compiler examples.

## The machines

| Capacity | Space-efficient profile | Time-efficient profile | Status |
|---|---:|---:|---|
| Physical qubits | 9,739 | 102,000 | User-supplied |
| Simultaneous factory jobs | 5 | 5 | User-supplied |
| Parallel gates | 1 | 1,160 | User-supplied |
| Parallel decoders | 5 | 1,160 | User-supplied |
| Classical bandwidth, bits/µs | 64 | 64 | Provisional assumption |
| Routing bandwidth, qubits/µs | 16 | 16 | Provisional assumption |

Both profiles use gate1q = 25,000 ns, gate2q = 50,000 ns, measurement = 550,000 ns,
reset = 250,000 ns, routing = 1,000,000 ns, decode = 1,000,000 ns and magic delivery =
120,000,000 ns, as requested. Pauli-frame update = 1,000,000 ns is an additional provisional
assumption. A cycle is 1 ns. `MachineSpec.lean` checks that the printed machine timings agree
with the `# holds` header used by the resource checker.

The factory contract provisionally reserves **128 physical workspace qubits**, a separately
allocated **7-qubit output**, one gate slot, one decoder, 8 bits/µs and 2 qubits/µs for one
120-ms job. These numbers are chosen test assumptions, not evidence for a distillation
implementation, encoded-state fidelity, or a published architecture. State `|T>` uses the
existing state identifier 0. No encoded T-state correctness is claimed by this example.

## Gadget and program contracts

| Scope | Operations after call expansion | Maximum live physical qubits | Completion bound |
|---|---:|---:|---:|
| `zzCheck` | 8 | 3 | 2,925,000 ns |
| `factorySample` | 4 | 137 | 120,250,000 ns |
| Whole program, either machine | 12 | 137 | 123,175,000 ns = 123.175 ms |

`zzCheck` allocates and prepares a check ancilla, routes it to two data qubits, applies two
CZ gates, measures in X, releases the check ancilla and decodes the syndrome. Its circuit is
the standard ideal parity-check pattern; the proofs in this folder establish its resource
and protocol contract, not its quantum instrument or fault-tolerance properties.

`factorySample` first allocates its output, requests magic with an explicit workspace, then
releases both workspace and unused output after delivery. It deliberately discards the output;
it is not a T-injection gadget. The request acquires its workspace atomically under the
existing syscall semantics. The factory service slot expires when that request completes;
the workspace stays owned until the explicit `release_ancilla` instruction.

Every peak includes the two input data qubits. Those two qubits remain owned at return.
The declared `ancilla: 136` is an address range, not an assertion that every address is live
at once. The 137-qubit peak includes data, delivered output and factory workspace together.
Both machines run the same sequential schedule, so this example demonstrates capacity
admission and does not demonstrate a speedup from the larger machine.

| Instruction | Quantum lifetime effect | Timed service / machine limit |
|---|---|---|
| `request_ancilla` | Opens the named physical leases; reset must finish before use | `reset_ns` |
| `H`, `CZ` | Holds already owned operands until completion | Gate latency and parallel gates |
| `route` | Holds its named qubits until routing completes | Routing latency and qubits/µs |
| `measure` | Holds its ancilla; creates a declared syndrome record; does not free the ancilla | Measurement latency and record bandwidth |
| `decode_syndrome` | Requires completed syndrome measurements | Decode latency, decoder count and record bandwidth |
| `request_magic` | Holds allocated output and opens explicit workspace leases | Magic latency, factory count and assumed internal services |
| `release_ancilla` | Returns exactly the named ready leases | Zero-duration ownership event |

The bandwidth rule reserves `ceil(1000 × transferred units / duration_ns)` for an operation's
whole duration. It is a service reservation model, not a claim about detailed packet timing.
This machine schema has no classical memory-capacity field or separate reset/measurement
controller count. The example checks the declared syndrome address and its producer/decode
ordering, but does not prove a bound on an independently provisioned classical memory pool.

## What the Lean files establish

- `MachineSpec.lean`: source-loaded machine capacities, exact timing agreement and explicit
  factory assumptions. Neither bandwidth nor factory footprint receives a silent default.
- `GadgetSpec.lean`: each parsed gadget satisfies its own time/qubit budget, respects its
  local register declarations and returns its temporary storage.
- `ProgramSpec.lean`: the actual expanded call sequence satisfies the whole-program budget
  on both machines. Shared rules bound every instruction prefix and every service axis at
  every instant. Negative controls reject too few qubits, missing decode, missing factory
  workspace release, missing output release and mismatched timings.
- [AuthoredResourceSpec.lean](../../QParamSpecSys/Certificate/AuthoredResourceSpec.lean): the reusable budget rule reads the existing
  strict certificate's ledger and operation windows. It introduces no second peak interpreter.

Parsing and source reflection happen at elaboration, like the existing `sys_def` command;
they are not a kernel proof of the text parser. The resource statements about the resulting
AST and field lists are kernel checked, with `#verify_clean` gates and no added axioms.
Round-trip and source-field readback checks run whenever `MachineSpec.lean` is checked afresh.

Machine values carry explicit units and are checked by `MachineUnits`. Resource contracts use
named blocks, for example:

```text
spec zzCheck:
  resource { qubits: 3 total, runtime: 2925000 ns }
```

`NamedResourceSpec` checks names, fields, indentation and units. `qubits` bounds maximum live
physical qubits and `runtime` bounds completion time. `spec program:` declares the whole-program
budget; `spec factory:` declares the factory implementation assumptions. Flat gadget-prefixed
keys are no longer surface syntax. The reader normalizes these blocks into the existing
internal budget representation, preserving the same resource proofs. The parser tests are
executable regression checks, distinct from the kernel-checked resource statements.

## Recheck

From the repository root, run `powershell -File scripts/drivers/CheckFTQVMSpecs.ps1`.
The script rebuilds dependencies, then freshly reads both external listings and checks the
machine, gadget and program modules in order. `scripts/drivers/CheckSystemResources.ps1` also runs
these checks as part of its broader compiler/resource validation.

The remaining compiler correctness work continues in `FormalRV/Compile/RESOURCE_CONTRACT.md`.
The larger checked compiler artifacts are under `FormalRV/Examples/CompilerExport`.
