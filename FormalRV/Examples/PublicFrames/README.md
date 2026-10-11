# Public gadget frame audit

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The actual public-frame, declaration and scheduling passes in
`compiler/test/public_frames.ml` emit these three files. They start with a physical gadget AST,
not a QEC source. Each has explicit machine, program and gadget specifications.

Two calls allocate names `{0,1}` and `{10,11}`, write syndrome names `{0,1}` and `{20,21}`,
and explicitly release all four ancillas. Formal arguments are deliberately reordered, with an
unused argument between the syndrome and ancilla bases. Sparse names are declarations, not
physical qubit counts: twelve ancilla names are declared but at most four are live.

| Machine | Call starts (ns) | Completion (ns) | Actual / opaque reserved peak |
|---|---|---|---|
| parallel | 0, 0 | 2000 | 4 / 4 |
| decoder_limited | 0, 2000 | 4000 | 2 / 2 |
| slow_decoder | 0, 0 | 2500 | 4 / 4 |

A local call prepares two qubits during 0–1000 ns, routes during 1000–1500 ns, applies CNOT
during 1500–1700 ns, and measures both qubits with two single-qubit instructions during
1700–1800 ns. Decoding occupies 1800–2000 ns (or 1800–2500 ns on the slow decoder).
Release occurs at 1800 ns after measurement. The opaque reservation lasts the full call.
One decoder therefore serializes the calls under their declared one-decoder profiles, even
though opening a gadget body could permit more overlap. This is the intended encapsulation rule.

Preparation demands 2 qubits/us per call; routing demands 4 qubits/us; two simultaneous
measurements generate 20 bits/us. The authored classical profile reserves that peak over the
whole call, including periods with less actual traffic. Both calls together require 4 ancilla
qubits/us, 8 routed qubits/us, and 40 bits/us. Decoding latency and decoder capacity are varied
separately. Factories, single-qubit gates, and frame updates are unused in these examples;
their sensitivity is covered elsewhere, not claimed here.

`Resources.lean` proves all three actual scheduled certificates through the existing canonical
framework. `Controls.lean` proves refusal after lowering any of the six used capacities. The cases
of `ftq_vm/ocaml/test/cases/public_frames.cases` check exact results, all five used latencies,
all six capacities, a qubit alias, and omitted allocation and release, which the resource VM
refuses. A record alias, omitted routing and omitted decoding are refused by the Python VM
(`DEPENDENCY_ORDER`, `ROUTE_REQUIRED`, `PENDING_SYNDROME`); the resource VM validates those three
listings and counts them in `protocol_findings` (`record_overwrite` 2, `gate_without_route` 2,
`syndrome_never_decoded` 4), rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
Latency mutations update both machine fields and redundant timing headers. They must fail on
actual readiness or call-duration constraints, not merely on inconsistent header text.

[PublicFrame.lean](../../Compile/System/Physical/PublicFrame.lean) proves uniform per-register offset transport for arbitrary parameter
valuations, instructions, traces, machine timing, service axes, and times. It preserves empty
ranges, Pauli annotations, exact allocation/release/workspace/consumption keys, and read/write
groups. It constructs the existing `IdentityTransport.OpImage` and reuses the canonical memory,
protocol and service-load theorems; it does not introduce another resource interpreter.
Historical allocation and record uniqueness are preserved in both directions, retaining factory
workspace and released names. This is an SSA preservation theorem for uniform relocation of any
trace, not a theorem that arbitrary compiler lowering generates a fresh trace in the first place.

The theorem covers uniform offsets within each public register. Distinct internal namespaces
that print as the same register but receive different offsets still need an injective identity
witness. The existing finite identity inference can check specific instances; this is not a
universal theorem for the OCaml traversal, nested call argument transport, or namespace merging.
These examples are upper-bound certificates; no matching all-schedules lower bound is claimed.
Quantum correctness of the local protocol and universal QEC/SSA compiler correctness also remain
separate obligations. Runtime guard resource admission remains fail-closed.

Regenerate with `dune exec test/public_frames.exe -- --export
../FormalRV/Examples/PublicFrames ../FormalRV/Examples/PhysicalRanges/fast.sysprog` from `compiler`.
Run `lake build FormalRV.Examples.PublicFrames.Controls` and
`dune runtest --root ftq_vm/ocaml` from the repository root.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.PublicFrames.Resources
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
