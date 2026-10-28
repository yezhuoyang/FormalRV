# Compiled maintenance and parameter scope

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These fixtures check the R2 maintenance implementation against the independent VM.
The compiler emits actual stabilizer circuits;
there are no executable `idle_extract` instructions.

`compiler/test/explicit_maintenance.ml` supplies a declared [[4,2,2]] code with XXXX and ZZZZ
checks and a valid two-qubit logical basis. The `rounds_*` cases use `Rules2.compile` on a
QEC input requesting extraction of block 0. R2 explicitly maintains the other data block.
The `.qec`, `.sysprog`, and `Source.lean` files are reproducible compiler artifacts. The
`family_*` cases exercise the same R2 statement builders and release pass on a symbolic
batch allocation followed by maintenance of every allocated encoded block.

| File | Hand calculation: peak physical qubits | Final time (ns) | Operations |
|---|---:|---:|---:|
| `rounds_0.sysprog` | 8 | 0 | 0 |
| `rounds_1.sysprog` | 9 | 19,400 | 36 |
| `rounds_3.sysprog` | 9 | 50,200 | 104 |
| `rounds_5.sysprog` | 9 | 81,000 | 172 |
| `family_0.sysprog` | 0 | 0 | 0 |
| `family_1.sysprog` | 6 | 10,700 | 20 |
| `family_2.sysprog` | 10 | 20,400 | 38 |

All files carry machine, gadget, and program specifications with explicit units. The machines
use 100 ns one-qubit gates, 200 ns two-qubit gates, 1,000 ns preparation/measurement/routing,
and 2,000 ns decoding. A four-site X check costs 3,900 ns; a Z check costs 3,800 ns. Thus one
round costs 7,700 ns. The extraction fixtures run r rounds on each of two data blocks and
two decoder batches for positive r: `2*r*7700 + 2*2000`. At zero rounds neither batch executes;
the eight declared data qubits remain allocated. Eight persistent data qubits plus one check ancilla
give the nine-qubit peak. A decoder reading `2*r` syndrome bits in 2 µs needs `r` bits/µs.

The batch fixtures first prepare `4*blocks` ancillas in 1 µs. Their separate machine therefore
declares **8 qubits/µs** preparation bandwidth, enough for the largest tested batch. Reducing
it to seven is rejected. The compiler conservatively holds two check ancillas together in
the encoded-ancilla register, giving `4*blocks + 2` peak qubits for positive batches.
All encoded blocks and check ancillas are explicitly returned. At zero blocks, both the
allocation and its matching return are absent; no phantom qubit or decoder is introduced.

`QParamSpecSys.ParameterScope` uses the existing materializer's expression closure. Its
structural checker visits every declared gadget and every loop body, including zero-trip
bodies. The generic transfer/substitution rules quantify over every supplied scalar witness.
They do not establish numerical address disjointness for all parameter values. `SSAFrames` now
proves injective addresses for arbitrary nested sequential/repeated namespace frames, including
zero sizes.
The compiler's separate checks cover free scalar names, shadowing loop binders, duplicate declarations,
unknown calls, arity, and all scalar payload fields. The printer no longer invents parameters.

Run from the repository root, with OCaml/dune on PATH:

```text
python3 -m unittest ftq_vm.test_compiled_maintenance
dune runtest --root ftq_vm/ocaml
```

The capacity, dependency and lifetime
mutations of `ftq_vm/test_compiled_maintenance.py` are rejected by the Python VM. Of those that
are cases of `ftq_vm/ocaml/test/cases/compiled_maintenance.cases`, the resource VM refuses all
but the dropped route of `rounds_1`, which it validates and counts under `gate_without_route` in
`protocol_findings`, one of the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
The full OCaml compiler suite is run separately with `dune runtest --force`.

## Precise remaining boundaries

The count-only R2 emission paths are replaced. An arbitrary continuous-protection policy is
not proved: maintenance is inserted at extraction boundaries and the existing preparation/
re-encoding sites. Carrying an enclosing encoded allocation into a loop's relocated frame
still requires an ownership interface; the compiler refuses that ambiguous maintenance case.
Conditional allocations are not unconditional outputs. A later use needs an explicit
ownership join; branch-local patch/seam capabilities are not exported after the guard.

The current symbolic scheduler retains conservative schedules; no optimality claim is made.

`ftq_vm/test_maintenance_quantum.py` runs full-program VM resource admission plus an independent
small state-vector simulation of the actual gate instructions. It tests a logical Bell pair across two
blocks, every individual nonzero-syndrome position, and an all-negative branch. Removing a
sign gate changes the syndrome despite remaining resource-feasible. An input outside the
codespace is disturbed, as required. Floating-point observations are regression tests.

R2 currently consumes the in-memory QEC AST. Its code argument must now exactly match the
input's code declaration.
The overall formalization goal remains incomplete.

## Check this example

From the repository root:

```sh
python3 -m unittest ftq_vm.test_compiled_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
