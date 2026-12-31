# Rules that only the comparison VM checks

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/SYMBOLIC_OCAML.md) ·
[Comparison VM](../../ftq_vm/TEXT_SYSPROG.md) · [From Python to OCaml](../design/PYTHON_TO_OCAML_MIGRATION.md)

The resource VM (`ftq_vm/ocaml/resource_vm.ml`) decides whether a listing fits its machine. The older Python VM
(`ftq_vm/sysprog.py`) writes out every operation and compares. It refuses some listings that the resource VM
validates. This document lists those rules, with what the resource VM does and what it reports in the field
`protocol_findings` of its verdict. The [VM guide](../../ftq_vm/SYMBOLIC_OCAML.md#protocol-findings-report-only)
defines each count.

## What these rules are about

Except for the storage of calls, none of them is about capacity. The resource VM charges every statement that
a listing prints, so a listing that it validates fits its machine as printed. The rules ask whether the
printed statements are enough, or are in a sensible order. A listing that leaves out a route or a decoder job
is validated with smaller figures than the complete one. A count above 0 in `protocol_findings` is therefore a
question about the listing, not about the arithmetic of the verdict.

An example is the fixture `ftq_vm/ocaml/test/fixtures/decode_missing_parity.v.sysprog`:

```text
program[data: 2, ancilla: 4, c: 4, syndrome: 4]:
  @0 ns  measure  basis=Z  data[1]  -> c[0]
  @2300 ns  c[0] -> parity  bits=1  ⊕ v < 1 . (c[0] ∧ 1)  -> c[1]
```

The Python VM refuses it with `DECODE_REQUIRED`, because `c[0]` is never decoded. The resource VM answers
`RESOURCE_VALIDATED` with `read_before_decode` equal to 1, first at line 9.

## The rules

The last column names a file of `ftq_vm/ocaml/test/cases` with a case of the rule.

| Rule | Python refusal | Resource VM | Reported as | Cases |
|---|---|---|---|---|
| A two-qubit gate has a completed route over both operands | `ROUTE_REQUIRED`, `GADGET_ROUTE_REQUIRED` | validates | `gate_without_route` | `compact_routing`, `public_interface` |
| A parity, frame update or guard reads a decoded bit | `DECODE_REQUIRED` | validates when no decode comes before the read; a decode still running is refused, `RECORD_UNDECODED` | `read_before_decode` | `guarded_named_ports` |
| A bit is written before it is read | `RECORD_NOT_READY` | validates when no write comes before the read; a write still running is refused, `RECORD_NOT_READY` | `read_unwritten` | `extraction_loops` |
| Every syndrome bit is decoded before the program ends | `PENDING_SYNDROME` | validates | `syndrome_never_decoded` | `decode_batching` |
| A record bit is written once | `RECORD_OVERWRITE`, `SSA_POTENTIAL_RECORD` | allows a second write; a read that would see the wrong value is refused, `RECORD_REWRITTEN` | `record_overwrite` | `potential_ssa` |
| Operations on one qubit or bit are listed in order of time | `DEPENDENCY_ORDER` | takes the order from the times; refuses `RECORD_REWRITTEN` when a read loses its value | nothing for qubits | `scheduled_extraction`, `parallel_readout` |
| Calls that share a qubit do not overlap, and a callee does not release a qubit of its caller | `CALL_OWNERSHIP`, `GADGET_BORROW`, `GADGET_MEMORY_BUDGET` | another rule, see [Call storage](#call-storage) | nothing | `call_readiness`, `call_storage`, `guarded_hierarchy` |
| The classical read of a guard's selector stands before the guard and ends before its body starts | `GUARD_SELECTOR_SERVICE`, `GUARD_NOT_READY` | another rule, see [Guards](#guards) | nothing | `guard_dependencies`, `guard_assembly` |
| A declared lower bound (`qubits_min`, `runtime_min`) is supported by the listing | `LOWER_BOUND_UNSUPPORTED`, `LOWER_SPEC` | does not read the fields | `would_refuse_require_specs` | `ancilla_preparation` |
| Returned storage and pending syndrome bits are declared | `GADGET_RETURN`, `PROGRAM_RETURN` | compares `returned_ancilla_qubits` of a gadget when it is written (`GADGET_RETURN_SPEC`); reads no other of these fields | `would_refuse_require_specs`, for a field that is not read | `call_storage`, `sysprog` |
| A called gadget has a contract with the six services | `GADGET_PROFILE`, `MISSING_SPEC` | measures the body; an incomplete list of services is refused, `GADGET_PROFILE` | `would_refuse_require_specs` | `gadget_services` |
| A `resource_interface` clause agrees with the body | `GADGET_INTERFACE`, `UNBOUND_PARAMETER` | does not compare the clause | nothing | `public_interface` |
| A gadget touches no more cells than its header declares | `GADGET_BOUNDS` | does not read the header widths of a called gadget | nothing | `declared_arena` |
| A comment header (`# holds ...`) agrees with the machine | `HEADER_MISMATCH` | ignores comments | `comment_lines` | |
| A range of cells is not reversed (`c[1:-1]`) | `EMPTY_RANGE` | reads no cell | nothing | `guard_empty_scope` |

`--require-specs` closes part of the list: it refuses every field that no check reads (`UNCHECKED_FIELD`), a
called gadget without a complete contract (`MISSING_SPEC`), and an unknown key in a `resource_interface` clause.
`would_refuse_require_specs` names the first such refusal in a run without the option.

### Source records

A `source` cell has the initial value 0. A read of a cell that no statement writes is admitted and counted in
`read_unwritten`. A read before the only writes of the cell is refused with `SOURCE_RECORD_UNWRITTEN`
([Source records](../design/VM_SOURCE_RECORD_ORDER.md)).

### Call storage

The rule of the resource VM is the rule of record. A call holds a borrowed qubit from its first to its last
use, piece by piece, and a qubit that the callee releases is storage consumed by the call. Two calls may
therefore use one qubit at different times within overlapping call spans. The Python VM holds the whole
footprint of a call, its private slots included, until the declared end of the call. The resource VM does not
follow that rule, because it refuses schedules that fit.

### Guards

The resource VM reads the selector of a guard at the start of the body: every selector bit must be written and
decoded by then. The Python analysis `ftq_vm/guard_dependencies.py` also asks for the printed classical read,
`SEL -> pauli_frame_update` before `when SEL:`, and starts the body after the end of that read. That
read costs one `pauli_frame_update_ns` per guard. The compiler places the body after the read;
`compiler/test/qec_to_sys/guard_after_read.ml` checks it on compiled listings.

A cell that is written only inside a guard counts as written for a reader outside it. The Python VM follows
the path on which the guard is skipped and refuses such a read. The resource VM validates it and counts
nothing (case `test_skipped_record_cannot_be_decoded` of `guard_paths.cases`).

## Compiled listings

For a listing that the compiler prints, its own checks cover part of the first four rules:

| Rule | Check of the compiler |
|---|---|
| Routes | `Sysc_check.syscalls` on every unit before allocation, `Helper_check.routes_present` on the printed listing |
| Records and decodes | `Record_discipline.records` on the printed listing: a decode reads written bits, and every syndrome bit is decoded |

No check of the compiler states that a parity or a frame update reads only decoded bits.

The verdicts of paper listings carry counts above 0. The causes are known:

| Finding | Cause |
|---|---|
| `gate_without_route` | the check gates of a round helper compiled with the option `local-rounds`, which need no route inside one planar patch; the compiler checks the exemption, and the VM cannot see it |
| `read_before_decode` | a reset by measurement: the qubit is measured and corrected with its raw outcome, which no decoder reads |
| `read_unwritten` | `source` cells that a program reads at their initial value, and reads whose addresses the VM merges into one range |
| `record_overwrite` | record bands that successive steps of one gadget use again |

## 8. Where the resource VM is stricter

The Python VM passes these listings and the resource VM refuses them.

| Refusal | Listing | Cases |
|---|---|---|
| `DUPLICATE_OPERAND` | a guard whose selector groups overlap, such as `when c[0:1], c[1]:` | `compiled_text_guards` |
| `CAPACITY_NOT_ADMITTED` | storage of two calls that touch at one instant, when the later call is written first; a loop charged at the bound over its trips | `call_memory` |
| `UNIT` | a decode with a qubit operand after `input_ns=... ns` | `sized_decode` |

The Python VM does not read `case`, `spec maintenance` or `decoder_bandwidth`. The rules for maintenance,
tables, streamed decodes and patches exist only in the resource VM. Where both VMs validate a test case, the
bounds of the resource VM are never below the figures of the Python VM. They are above them where a declared
call span or contract is charged in full.

## How it is checked

- `ftq_vm/ocaml/test/expected.tsv` has a listing with the violation (`.v`) and one without (`.c`) for the first
  five rules, with the expected count and first line.
- `ftq_vm/ocaml/test/cases/*.cases` holds the listings of the Python tests. A `note` gives the answer of the
  Python VM where it differs.
- `dune runtest --root ftq_vm/ocaml` runs both.

## Limits

- The counts are upper bounds for a program with loops, guards, cases or calls. A refusal would need exact
  producers, so none of these findings refuses.
- An interface clause, header widths and the order of quantum gates on one qubit are neither checked nor
  counted by the resource VM.
