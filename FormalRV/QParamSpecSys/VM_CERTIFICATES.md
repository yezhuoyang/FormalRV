# Final VM admission and local proof specialization

## Human-visible gadget interfaces

`resource_interface` extends a gadget's authored resource specification with borrowed/private/
returned qubit identities, private reservation size, record inputs and outputs, required decoded
controls, pending syndrome outputs, exact decoding effects, and the `routing: local` policy.
The syntax and field meanings are documented in
[PublicGadgetInterface](../Examples/PublicGadgetInterface/README.md).

## Existing resource certificate commands

For the computed-argument VM example and the direct-extraction boundary, see
[the caller-scope audit](CALLER_SCOPE_AUDIT.md). It records the distinction between completed
translation validation and the still-open universal compiler theorem.

`ResourceCertificateCommand` emits `vm_certificate` from every successful
`sys_certify_*` invocation. This bundles the existing physical execution certificate with
source ownership, opaque service/memory reservations, and full call-return deadlines.
The older generated `certificate` remains available for primitive-trace theorems.
Use **`vm_certificate` for the complete VM admission claim**.

`VMResources.Certificate` and `VMResources.ScheduledCertificate` fix the same parsed file,
machine fields, factory specifications, and program budget across these obligations.
Their `same_source` theorems prove that the service groups expand to the exact physical
source operations (before the scheduled variant's checked permutation).
No external VM result is a Lean premise. No new resource evaluator is introduced.

The bundle exposes both physical and opaque qubit bounds, machine qubit capacity, every
reserved service axis at every time, full-window quantum exclusion, and call completion.
Its physical component retains protocol/lifetime checks, primitive timing bounds, and
the existing lower-bound theorems. Service admission covers gates, factories, decoders,
classical bandwidth, routing bandwidth, and ancilla bandwidth. The existing machine
timing model supplies each operation's duration and readiness.

## Parametric local proofs

The independent Python audit executes fresh text instances at indices 0, 1, 7, and 99,999.
It checks the changing address/time, physical and reserved peaks, preparation bandwidth,
and explicit release. The same suite executes loops with 0, 1, 2, 3, 10, and 1,000 trips.

## Executable call families

The zero-period loop of `parametric_loop.sysprog` intentionally runs two calls in
parallel on distinct data qubits. Both `parametric_calls.sysprog` and `parametric_loop.sysprog`
have physical peak 2, primitive completion 100 ns, and reservations through 1,000 ns. The authored program budget is 2 qubits / 1,500 ns.

The independent VM rejects inadequate gate capacity, missing caller ownership,
and shared-data overlap. The VM also checks a 1,000 ns call against an invalid 999 ns program deadline and executes identity 99,999
with all 100,000 caller data qubits explicitly allocated. The positive observations match
between the loop-variable and literal-argument programs.

The independent VM checks four retimings, including reversed
source/time order. A discovered diagnostic bug is fixed: a missed opaque return deadline
now reports the occupied call horizon, rather than incorrectly saying that an earlier
primitive finish exceeded the deadline.

## Time-dependent local call proofs

`timed_parametric_loop.sysprog` has three calls
on the same data qubit in adjacent 1,000 ns intervals, with an explicit ancilla preparation
and release on each trip. The loop uses a positive period in microseconds. The strict VM
obtains 2 peak qubits and 3,000 ns completion, with one occupied gate slot and
1 ancilla qubit/us.

The independent VM varies gate latency through 1, 250, 1,000 and invalid 1,100 ns, and rejects
insufficient qubit capacity and a 2,999 ns deadline for the mixed loop.

## Uniform clock transport for arbitrary finite composites

`composite_delayed.sysprog` adds 700 ns at the
program boundary. Independent full VM admission checks its exact text and the equality
of its physical operations and opaque event sequence with the translated originals.
Its physical finish is 4,200 ns, its outer return horizon is 4,700 ns, and both physical
and reserved qubit peaks are 4.

The strict VM also shifts the existing mixed protocol/factory workload by 1 ns, 700 ns,
and one second. Every service axis is exercised and its peak stays unchanged. Partial
translation is rejected: moving the callee but leaving a consumer at its old time violates
outer ownership, or decoder readiness when their data footprints are separated.

## Injective identity and equal-work parameter transport

`IdentityTransport.Renaming` gives separate injective maps for qubits and classical records,
preserving register tags. `OpImage` is a decidable, local relation between two instructions
under two scalar environments. It compares their evaluated operand lists, allocation/release
and workspace lists, record lists, validity flags, opcode payloads, and start times. It does
not ask for successful execution, a final ledger, or a resource bound. The opcode constructor
and payload syntax stay fixed; payload values must agree across the two environments.

`memory_run` and `protocol_run` prove equality of the existing interpreters under the
renamed incoming state. They preserve failures as well as successes. `execution` reuses an
arbitrary finite execution certificate with the same peak bound. `OpImage.comp` composes
local relocation equations, so nested rebasing need not re-prove interpreter correctness.

`IdentityServices` preserves all six service loads and peaks, including declared factory
traffic, and reuses a certified group's complete reservation. It also preserves the factory
implementation-contract admission check.

`mixed_renamed.sysprog` is the mixed workload with
loops, nested calls, routing, decoding, magic production, explicit workspace release, and
frame updates, renamed: it swaps data indices 0/1 and moves ancilla indices by
100, syndrome indices by 200, and ordinary record indices by 20. Virtual address bounds
increase; the machine's live-qubit budget stays 6. The strict VM observes 54 operations,
23,800 ns, and physical/reserved peaks of 6. Physical classical traffic peaks at 21 bits/us;
opaque caller reservations require 40 bits/us.

The target text receives independent full VM admission. This is not yet an automatic transformation
of every source-indexed whole-file certificate. General loop-count/work-changing parameters,
source-layout reconstruction, quantum denotation transport, and the OCaml executable refinement
remain separate obligations. The resource/protocol relation must not be used as a quantum
correctness relation: it intentionally compares the fields those existing checkers inspect.

## Canonical ordering transport from local actions

`boundary_relocated.sysprog` moves an ancilla
to index 37 with the physical budget still 2. Release, inner return, outer return and
caller reuse all occur at 1,000 ns in that order; the complete program finishes at
1,100 ns with peak 2.
Independent VM tests accept the relocated and delayed boundary schedules and reject
caller reuse at 999 ns and an ancilla release after return. The concrete text still gets
independent full VM admission, including all machine-service checks.

## Source-indexed epoch transport

`scoped_offset.sysprog` has a zero-period caller loop that invokes two disjoint envelopes
concurrently; their inner loops run from 2 through 4 with a 1 microsecond period and explicit
ancilla allocation/release. The base text has 18 physical instructions, 10 calls, peak 4 qubits,
physical completion 3,500 ns and last return 4,000 ns. The strict VM checks delays 0, 1, 700
and one billion nanoseconds and still rejects reduced
ancilla bandwidth (`SERVICE_CAPACITY`) and reduced qubit capacity (`QUBIT_CAPACITY`).
An existing empty nested-call fixture also confirms that shifted return horizons do not
change its zero physical completion time.

## Whole loop callers from rebound local contracts

`rebound_pair.sysprog` has a zero-period loop that calls `produceMagic(40 + 3*i)` twice and
explicitly releases both returned outputs. The concurrent schedule takes 6,000 ns, peaks at
6 qubits and reserves 2 units on every service axis. Reducing any individual service capacity
to 1 is rejected by the independent VM.
Aliasing both call bases or omitting the caller's output releases is rejected.
Starting production at 999 ns is rejected with `QUBIT_BUSY`: preparation finishes at
1,000 ns.

`rebound_pair_sequential.sysprog` executes the same instructions sequentially: 3 qubits,
12,000 ns, and 1 unit on every service axis. The independent VM checks the same observations.

## Automatic local templates and identity inference

`automatic_nested.sysprog` has four nested invocations at descending
bases `100 - 3*i`. The complete caller has 16 primitive instructions, 12 peak qubits, a 6,000 ns
runtime, and physical/reserved peaks of 4 on every service axis. Independent VM tests also
check 0, 1, 2, 3, 5 and 8 loop trips against hand calculations and reject each capacity
reduction, shared factory workspace and leaked returned outputs.

Factory-capacity controls now update the redundant scheduling header consistently and
require `SERVICE_CAPACITY`. This fixes earlier tests that could stop at `HEADER_MISMATCH`
before exercising the intended resource invariant.

## Remaining end-to-end obligations

This interface does not prove universal correctness of the OCaml QEC compiler.
The complete VM examples still check primitive physical execution independently; they do not replace that check for arbitrary large programs.

On 2026-09-09, `scripts/vm_audits/audit_system_paper_inputs.py` refused all three current paper artifacts
with `MISSING_SPEC`: their legacy text has no machine and program specification blocks.
The script records SHA-256 hashes of the exact byte snapshots sent to the strict parser.
It performs no execution and claims no paper resource theorem. These inputs must be
regenerated consistently with explicit machine/factory assumptions and resolved table
inputs before full physical paper certificates can be constructed. Prepending a default
machine to legacy schedules would not establish that consistency. Source-level paper
theorems elsewhere in the repository are distinct from this physical VM obligation.

Reproduce from the repository root:

```text
python -m unittest discover -s ftq_vm -p "test_*.py"
dune runtest --root ftq_vm/ocaml
python scripts/vm_audits/audit_system_paper_inputs.py --output compiler/_scratch/resource-review/PAPER_VM_READINESS.json
```

The final command intentionally exits with status 1 when an input is refused.

### Quantified pulse work and small scheduled code checks

The small examples exposed and fixed a compiler scheduling defect: local-zero R2 gadget
frames were summarized before the renderer's address rebasing. Using the existing export
transformation removes false dependencies and restores real record dependencies. The actual
optimizer now obtains the verified LP2 parallel schedule at 17400 ns instead of 32800 ns.
The example README records exact bounds, reproduction commands, and remaining proof boundaries.
No paper program was changed or newly claimed verified in this work.

### Symbolic mixed-batch bodies

`CallMemoryIterations` preserves global call IDs and canonical event ordering while composing
local memory proofs.

The independent VM audit covers seven count/epoch combinations through 1002 iterations.

Three additional nested `.sysprog` fixtures vary preparation latency, gate latency, and ancilla
bandwidth. Their final times are 2000, 4500, and 8750 ns with two qubits. See
`Examples/GadgetServices/MACHINE_VARIANTS.md`. The updated full VM suite passes 214 tests.
