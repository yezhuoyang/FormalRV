# Compiled maintenance and parameter scope

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These fixtures check the R2 maintenance implementation against the independent VM and the
canonical Lean resource/protocol framework. The compiler emits actual stabilizer circuits;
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

`Proofs.lean` recognizes every requested and inserted data-block round directly from the
parsed emitted instructions. It reuses `Compile.SystemExtraction.checked_round_measures_code`
to connect their measured observables to the exported source stabilizers. It also bundles
the physical certificate with source completion, ownership, and service reservations.
`Families.lean` proves the batch resource observations and complete release.

`QParamSpecSys.ParameterScope` uses the existing materializer's expression closure. Its
structural checker visits every declared gadget and every loop body, including zero-trip
bodies. The generic transfer/substitution rules quantify over every supplied scalar witness.
They do not establish numerical address disjointness for all parameter values. `SSAFrames` now
proves injective addresses for arbitrary nested sequential/repeated namespace frames, including
zero sizes. `ParametricSSA.lean` applies those rules to the actual parsed extraction call arguments,
gadget writers, inserted maintenance writers, allocation sites, and register headers. It proves
their address uniqueness and bounds for **every natural round count**, not just 1, 3, and 5.
This covers that emitted extraction schema; it is not universal R2 allocator verification.
The compiler's
separate checks cover free scalar names, shadowing loop binders, duplicate declarations,
unknown calls, arity, and all scalar payload fields. The printer no longer invents parameters.

Run from the repository root, with OCaml/dune and Lean on PATH:

```text
python -m ftq_vm.audit_compiled_maintenance --lean --report compiler/_scratch/resource-review/COMPILED_MAINTENANCE_AUDIT.json
```

The audit regenerates artifacts in a temporary directory and compares their bytes, executes
all compiled maintenance cases and the selected nested-call/idle/caller examples, runs the Python
regressions, freshly elaborates the example and generic proof files, and checks source hashes
before and after. Circuit/parameter
mutations are rejected in Lean; eight capacity/dependency/lifetime mutations are rejected
by the VM. The full OCaml suite is run separately with `dune runtest --force`.

## Precise remaining boundaries

The count-only R2 emission paths are replaced. An arbitrary continuous-protection policy is
not proved: maintenance is inserted at extraction boundaries and the existing preparation/
re-encoding sites. Carrying an enclosing encoded allocation into a loop's relocated frame
still requires an ownership interface; the compiler refuses that ambiguous maintenance case.
Conditional allocations are not unconditional outputs. A later use needs an explicit
ownership join; branch-local patch/seam capabilities are not exported after the guard.

`MixedSourcePlan` now constructs nested source plans automatically, including each loop trip and
each call's exact entry and return. A general source-determinism theorem ties the primitive erasure
to `SourceServices` admission. See [source plan checks](../MixedSystemCalls/SOURCE_PLANS.md).
Deriving the entire mixed physical/protocol execution solely from local callee contracts, without
checking a global run, remains open. Plan generation and finite execution checks do not establish it.
The current symbolic scheduler retains conservative schedules; no optimality claim is made.

`Quantum.lean` now strengthens the per-check observable result to the exact ideal instrument
of the explicit maintenance circuit. It reflects each source text, checks the source code,
proves each child round locally, and composes the children through
`Compile.MaintenanceQuantum.check_chunks`. Every syndrome branch is covered: for an input
fixed on both sides by the signed source stabilizers, the all-zero branch returns the same
density and every branch with a nonzero syndrome is the zero matrix. The density includes
all eight data qubits, so the maintained block may be entangled with the other block.
The same program's existing certificate supplies all machine service bounds and resource
observations: 9 qubits and 19400 / 50200 / 81000 ns for 1 / 3 / 5 rounds.

The reusable theorem permits arbitrary code declarations, block offsets, ambient widths,
and round counts when the executable local checks pass. It supports signed and non-CSS
rows through the existing retained-word instrument. The companion
`../SignedExtraction/Maintenance.lean` applies it to actual five-qubit and YY outputs under
different machine profiles, including the negative-sign examples with two and three rounds.
The compiler's uniform maintenance-insertion policy, the correspondence between the retained
word instrument and an independent physical-wire quantum semantics, runtime-guard composition,
and universal compiler SSA preservation remain separate obligations. No physical noise
correction or decoder implementation is inferred from ideal codespace preservation.

`scripts/vm_audits/audit_maintenance_quantum.py` saves `QUANTUM_VM_AUDIT.json`: full-program VM resource
admission plus an independent small state-vector simulation of the actual gate instructions,
with hashes of all seven QEC/SysProg artifact pairs. It tests a logical Bell pair across two
blocks, every individual nonzero-syndrome position, and an all-negative branch. Removing a
sign gate changes the syndrome despite remaining resource-feasible. An input outside the
codespace is disturbed, as required. Floating-point observations are regression tests and
are never accepted as Lean proof inputs.

R2 currently consumes the in-memory QEC AST. Its code argument must now exactly match the
input's code declaration. The reproduced text/export association is checked by the auditor;
it is not a theorem about reparsing arbitrary edited `.qec` text through the OCaml CLI.
The overall formalization goal remains incomplete.

## Independent primitive-word bridge (2026-09-12)

[MaintenancePrimitives.lean](../../Compile/Extraction/MaintenancePrimitives.lean) connects the existing independently addressed X/Y/Z and
signed-phase matrix reader to `MaintenanceQuantum.run`. Its equality holds for arbitrary input
matrices and every outcome list, including failure on a wrong outcome count. The generic monadic
fold retains check order and multiplicity; the source recognizer and primitive reader must both
accept every actual check. It reuses the existing primitive matrices, preparation/readout and
partial trace. No probability, matrix equality or VM observation is assumed as a proof premise.

`PrimitiveQuantum.lean` applies this bridge to the actual compiler-inserted maintenance at block
offset four for one, three and five rounds. The imported `Quantum` file supplies exact source
text/code and complete output partitions, and its resource companion still checks the same full
SysProg. All eight data qubits are retained in the matrix, including entangled spectators.
`../SignedExtraction/PrimitiveMaintenance.lean` adds the positive/negative five-qubit and YY
instances, a normalized nonzero negative-YY input, an impossible syndrome branch, and controls
for outcome arity and an invalid scratch register.

Validation: 40 clean gates across the new core and two example modules, at 4000 MB. The focused
independent maintenance suite passes 35 tests. `compiler/_scratch/resource-review/`
`maintenance-primitives-quantum-vm.json` records seven full VM/quantum cases and fourteen
QEC/SysProg hashes. Logs are `maintenance-primitives-final.log`,
`compiled-maintenance-primitives-final.log`, `signed-primitive-maintenance-final.log` and
`maintenance-primitive-vm-regression.log` in the same directory.

This closes the ordered primitive-word composition link for these maintenance circuits under
the existing virtual primitive and preparation/readout contracts. A full physical-wire allocation,
reset/readout implementation bridge, continuous-protection insertion policy and universal
QEC/SSA compiler correctness are still separate obligations. No noisy decoder guarantee follows.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CompiledMaintenance.Proofs
python -m unittest ftq_vm.test_compiled_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
