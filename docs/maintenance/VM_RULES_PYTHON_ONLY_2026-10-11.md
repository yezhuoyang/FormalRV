# S9: the rules only the Python VM enforces, rule by rule

[Soundness audit](SOUNDNESS_AUDIT_2026-10-10.md) (S9) · [Evaluator inventory](EVALUATOR_INVENTORY_2026-10-11.md) · [Python migration](../design/PYTHON_TO_OCAML_MIGRATION.md)

2026-10-11; VM and compiler sources of `929effbe`; read-only investigation. Tags: **[run]** observed,
**[read]** read in code or documents, **[inf]** inferred. Reproducers (98 violation/control pairs),
the runner and every verdict are in `D:/formalrv_work/soundness-20261010/s9rules/` until the ports
land with their fixtures as dune tests.

**Owner decisions (2026-10-11).**
1. *High and medium rules* (1 routes; 2 decode before a parity or frame read; 3 read of a never-written bit; 4 undecoded syndrome at the end): **report first, then enforce.** Each rule enters the OCaml VM as a counted finding in the verdict with its first offending line; the three paper listings are run and every count explained (masked slots, the `local-rounds` route exemption); then each rule becomes a refusal with its exemptions explicit. Rules 2-4 first, routes second.
2. *Call storage* (rules 9, 10): **the OCaml semantics are the rule of record** (a callee's release is consumed storage; a piece is held from its first to its last use). The Python rules are not ported; their tests are retired with the Python VM.
3. *Low rules* (5-8, 11-15): **strict by default.** The `--require-specs` refusals become the default, `#` lines in a listing are refused, the cheap checks are ported (source order, header widths, return fields), overwrites are a reported count first, and a `resource_interface` clause is checked or rejected as unread. Where this would refuse a paper listing as emitted today (both carry `qubits_min`/`runtime_min`), the impact is measured first and the compiler or the check is fixed before the default changes.

**Method.** Each case is a violation and a control listing. Python VM: `python -m ftq_vm run-sysprog
F --json`. OCaml VM built from that head (source sha1 `b5ec1674`): `F --json --validate-resources` in
D (default), A (`FORMALRV_VM_ACTUAL_SERVICES=1`), M (`--classical-memory`), AM, and R
(`--require-specs`, as `scripts/point_folder.py:727`). Every control passes both VMs in D, A, M and
AM [run].

## Summary

- **Covered:** 58 Python refusals are refused by the OCaml VM in all four configurations, 42 under the
  same code and 16 renamed, including a gate on a magic output before delivery and measurement after
  release.
- **Admitted:** 29 violations in 13 rule families pass all four configurations. None under-counts
  the printed schedule (storage and reservation probes were refused correctly). The harm is a
  listing that omits required work, or orders classical data impossibly, and is validated at a
  smaller figure.
- **High:** a two-qubit gate with no route; a parity or frame update on a never-decoded bit; a read
  of a never-written bit. The VM compares only producers issued before the read, contrary to
  `ftq_vm/SYMBOLIC_OCAML.md:111-113`.
- **Medium:** an undecoded syndrome at program end.
- **Low:** overwrite, lower bounds and return fields (`--require-specs` already refuses the unread
  fields), source order, header widths, missing contracts.
- **Paper listings:** all three are staged-compiler output; the compiler's checkers C4, L1, L3, K6
  and C6 establish routes and decode inputs there; "a parity reads decoded bits" has no
  listing-level checker (F21 of `docs/design/QEC_TO_SYS_PASSES.md`).
- **Side finding (low):** a bare `parity bits=N` line makes the OCaml VM exit 2 on an uncaught
  `Invalid_argument`, with no JSON (`resource_vm.ml:5281`).

## 1. Rule table

`ok×4` = RESOURCE_VALIDATED in D, A, M and AM. Lines are of `ftq_vm/sysprog.py` and
`ftq_vm/ocaml/resource_vm.ml`. The Python VM refuses every violation with the named code [run].

| # | Python rule (line) | OCaml counterpart (line) | Class | OCaml on the violation [run] |
|---|---|---|---|---|
| 1 | ROUTE_REQUIRED (1057) | none | b | ok×4, R ok |
| 2 | DECODE_REQUIRED (1064), no decode before the read | none: producers issued after a read are ignored (2135-2143) | b | ok×4, R ok |
| 2a | DECODE_REQUIRED, decode unfinished | RECORD_UNDECODED (2152) | a | refused ×4 |
| 3 | RECORD_NOT_READY (1061), never written or written later | none; M counts `records_read_unwritten` (2747) | b | ok×4, R ok; M reports 1 |
| 3a | RECORD_NOT_READY, write unfinished | RECORD_NOT_READY (2148) | a | refused ×4 |
| 4 | PENDING_SYNDROME (1111) | none; M counts `syndrome_never_decoded` (2736) | b | ok×4, R ok; M reports 1 |
| 5 | RECORD_OVERWRITE (1077) | none: a cell may be rewritten (2135) | b | ok×4, R ok |
| 6 | LOWER_BOUND_UNSUPPORTED (914, 960), LOWER_SPEC (907, 929) | none; UNCHECKED_FIELD (3633) under R | b | ok×4; R refuses violation and control |
| 7 | PROGRAM_RETURN (1118); GADGET_RETURN on pending bits (1212) | none; UNCHECKED_FIELD under R | b | ok×4; R refuses both |
| 8 | GADGET_RETURN (1206), undeclared returned ancilla | GADGET_RETURN_SPEC (3765), only when the field is written | b | ok×4, R ok |
| 9 | GADGET_BORROW (1150) | none: a callee's release is "consumed" storage (2021-2028) | b | ok×4, R ok |
| 10 | CALL_OWNERSHIP (`ownership.py:52, 66`) | none: inputs are held per piece, first to last use (2037, 2061) | b | ok×4, R ok |
| 11 | DEPENDENCY_ORDER (989) | none: events sorted by time (2005) | b | ok×4, R ok |
| 12 | GADGET_BOUNDS (684) | none: header widths unread (1151) | b | ok×4, R ok |
| 13 | GADGET_PROFILE without services (785); MISSING_SPEC (372); SPEC (374) | inferred (3685); MISSING_SPEC, UNCHECKED_SPEC under R | b | ok×4; R refuses |
| 14 | GADGET_INTERFACE (1140-1205), GADGET_ROUTE_REQUIRED (1191) | none: the clause is stored, not read (3545) | c | ok×4, R ok |
| 15 | HEADER_MISMATCH (392), `# holds` lines | none: comments dropped (1185) | c | ok×4, R ok |
| 16 | CALL_SERVICE_CAPACITY (788) | CAPACITY_NOT_ADMITTED (5824) | a in D, M | refused D, M, R; ok in A, AM (measured services, by design, 3809) |

Class (a), refused in all four configurations [run]: under the same code (42): QUBIT_BUSY, ANCILLA_LEAK,
SSA_REALLOCATION, DOUBLE_ALLOCATION, REGISTER_BOUNDS, USE_BEFORE_ALLOCATION, QUBIT_CAPACITY,
PROGRAM_BUDGET, GADGET_BUDGET, CALL_SPAN, FACTORY_OUTPUT, FACTORY_WORKSPACE, DECODE_INPUT,
MEASUREMENT_OUTPUT, RECORD_WRITER, PARITY, ARITY, DUPLICATE_OPERAND, OPCODE, IMPLEMENTATION_REQUIRED,
COUNT, ALLOCATION_SHAPE, RECURSION, UNKNOWN_GADGET, DURATION, WITNESS, UNBOUND_PARAMETER,
DUPLICATE_FIELD, UNIT, partial GADGET_PROFILE. Renamed (16): SERVICE_CAPACITY and CALL_QUBIT_CAPACITY →
CAPACITY_NOT_ADMITTED; GADGET_SERVICE_BUDGET → GADGET_PROFILE_NOT_ADMITTED; GADGET_MEMORY_BUDGET →
GADGET_BUDGET; PROGRAM_MEMORY_BUDGET → PROGRAM_BUDGET; GADGET_RETURN (wrong count) →
GADGET_RETURN_SPEC; USE_BEFORE_ALLOCATION → USE_AFTER_RELEASE or DOUBLE_ALLOCATION; WORKSPACE_ALIAS →
DOUBLE_ALLOCATION; EMPTY_RANGE → ARITY; LEGACY_ADAPTIVE → OPERAND; DECODE_INPUT_TIME → DURATION;
EMPTY_BODY → LOOP; DECLARATION → PROGRAM. Neither VM tracks magic-state consumption [read].

## 2. Class (b): what is admitted, and the port

No class-(b) admission under-counts the printed schedule [run]. `SYMBOLIC_OCAML.md:91-99, 177` and
the verdict's `scope` text (`resource_vm.ml:6042`) disclaim routes, record SSA, interfaces and lower
bounds [read].

**Rule 1, routes. High.** Admitted: a CNOT with no route; the validated routing reservation falls
from 2 to 0 qubits/us [run]. Checked elsewhere [read]: C4 `Sysc_check.syscalls`
(`sysc_check.ml:77`, gates at 156-163) on every unit before allocation; L1 `walk_line`
(`sysc_listing.ml:111`) on helper bodies of the final listing; L1r `routes_present`
(`sysc_listing.ml:662`) on the other units, only with `local-rounds`; K6 and C6 carry operations
and their order to the listing. Port: in the frame checker, a two-qubit gate needs a route action
of its own scope over both operands, complete by the gate's start and not invalidated by a later
route, request or release (C4's rule). It must carry the `local-rounds` exemption, whose proof
(L2b, `sysc_listing.ml:798`) reads the code declaration, which the VM does not.

**Rules 2-4, decodes and producers. High (2, 3), medium (4).** Admitted: a parity or frame update
on a never-decoded bit, a read of a never-written bit, an undecoded syndrome at the end; in the
pending-syndrome case the dropped decode removes one decoder and 2,000 ns [run]. Checked elsewhere
[read]: L3 `Sysc_listing.records` (`sysc_listing.ml:2562`) proves every decode band written before
its decode and every syndrome bit decoded; that a parity or frame reads decoded bits is checked by
no listing checker (F21). Port: at program scope in `check_records`, refuse a value read with no
earlier decode (RECORD_UNDECODED), a read with no earlier write (RECORD_NOT_READY), and a syndrome
write that no decode follows (PENDING_SYNDROME). The M-mode counters already compute the last two.

**Rule 5, overwrite. Low.** Port: a second write to a non-source cell is refused; first as a
report-only count, because loops legitimately reuse bands today.

**Rules 6-8, lower bounds and return fields. Low.** R already refuses the unread fields. Port: the
lower-claim check for written-out frames and UNCHECKED_FIELD by default elsewhere;
`pending_syndrome_bits` compared with the summary's undecoded syndrome writes;
`returned_ancilla_qubits` required whenever a gadget returns storage.

**Rules 9-12. Low.** Rules 9 and 10 contradict documented OCaml semantics (consumed allocations;
per-piece borrow windows, `SYMBOLIC_OCAML.md:101-107`): the port would refuse schedules the VM
admits today, so each needs the owner's decision on the rule of record first. Rule 11: per-identity
source order within a frame. Rule 12: footprint cardinality against the header extents.

**Rule 13. Low.** No new check: make the three R refusals the default.

**Gate for every port:** the corpus identical except the named controls, in D, A, M, AM and R;
random differential cases against written-out forms; the three paper listings re-run.

## 3. The three paper listings (not run)

- All three are staged-compiler output with `--maintenance background` [read]. The Python VM cannot
  read a maintenance contract [run]. So a violation of rules 1-4 reaches them only through a compiler
  fault that C4, L1, L3, K6 and C6 all miss, or a hand edit [inf]; `SYSC_LISTING_REPORT_ONLY=1` turns
  the listing refusals off [read].
- **The ports of rules 1 and 3 can refuse paper listings.** Gidney2025 is compiled with
  `local-rounds`. Its committed verdict `vm_paper_q1M_9dabe3ba.json` reports `records_read_unwritten`
  18,991,387,412,757,887 and `syndrome_never_decoded` 0; `CainXu2026.vm.json` reports
  5,314,904,872,516 [read]. Likely cause: decodes of masked slots that are never written (F23) [inf].

## 4. Reverse direction [run]

The Python VM passes a classical-memory violation and a service-window violation that the OCaml VM
refuses, and it cannot read `case`, `when`, `spec maintenance` or `decoder_bandwidth`: the
maintenance, table, guard, streamed-decode, patch and `--require-specs` refusals have no Python
counterpart [read].

## 5. Retiring the Python VM

Owner rule of 2026-10-11: the rules and the tests move into the OCaml VM. Proposed order of the
ports, each with the gate above: rules 2-4 (the counters exist), 1 (with the exemption), 13, 6-8, 12,
11, 5; 9 and 10 after the owner's decision; 14 and 15 as decisions too (implement the interface
comparison; refuse `#` lines).

**Test migration** (text scan of every `ftq_vm/test_*.py`, then 30 functions read by hand): 169
modules; 146 name only the Python VM, with 823 test functions.

| Class | Text scan | Hand sample of 30 | Estimate |
|---|---|---|---|
| (i) an OCaml VM run on a listing with an expected verdict, code or figures | 556 | 19 | 450-520 |
| (ii) blocked on a rule the OCaml VM lacks | 150 | 3 | 80-150 |
| (iii) Python-only machinery | 117 | 8 | 220-250 |

(ii) by rule (a test may count twice): call footprint (rule 10) 46; decode, pending, producer and
overwrite (rules 2-5) 40; lower bounds (rule 6) 30; routes (rule 1) 12; returns and borrow (rules
7-9) 12; order, widths, headers and interface (rules 11, 12, 14, 15) 17. Feasibility of (i): the
OCaml VM validates all 40 hand-calculated fixtures of `SystemScheduling` and `SystemAudit` with the
expected peak and run time [run]; expected codes need the 16 renamings of section 1.
