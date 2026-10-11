# S9: the rules only the Python VM enforces, rule by rule

[Soundness audit](SOUNDNESS_AUDIT_2026-10-10.md) (S9) · [Evaluator inventory](EVALUATOR_INVENTORY_2026-10-11.md) · [Python migration](../design/PYTHON_TO_OCAML_MIGRATION.md)

2026-10-11; VM and compiler sources of `929effbe`; read-only investigation. Tags: **[run]** observed,
**[read]** read in code or documents, **[inf]** inferred. Reproducers (98 violation/control pairs),
the runner and every verdict are in `D:/formalrv_work/soundness-20261010/s9rules/` until the ports
land with their fixtures as dune tests. The pairs of rules 1-5, the bare parity line and two
`--require-specs` pairs are fixtures of `ftq_vm/ocaml/test` since the report-only step (section 6).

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

## 6. Report-only step (2026-10-11, branch `vm-rules-20261011`)

Owner decisions 1 and 3, first step: rules 1-5 and the three strict defaults are counted, nothing
is refused. Every verdict carries `protocol_findings`
([what each count means](../../ftq_vm/SYMBOLIC_OCAML.md#protocol-findings-report-only)). The side
finding is fixed: a bare `parity bits=N` is refused `PARITY`.

**How the rules are read.** Rule 1 in the frame checker, on a frame's own route and gate
statements. Rules 2 and 3 in `check_records`: a read's cells that no earlier producer of its frame
answers leave the frame as a need, which each enclosing frame compares again; what reaches the
program is counted. Rule 4 at program scope, port against port. Rule 5 per frame and across a
loop's trips. The classical-memory counters of section 1 are not used: that matcher runs only in
the M configurations, its exports and imports enter the summary-reuse and abstraction guards
(running it everywhere could change which walks are kept), it times a read at the instruction's
end, and it has no decode [read].

**No other field changes** [run]. Base: the parity fix. Candidate: the findings (VM source sha1
`847d6410`). The new key removed, then compared:

| Check | Result |
|---|---|
| `vm-corpus`: 635 listings (594 and the 41 fixtures) x 5 configurations | 3,175 identical, no work counter changed |
| `vm-random --count 150 --seed 20261010` | 5,436 runs, 0 differences |
| Gidney2025 `PaperMachine_q1M`, base beside candidate | every field identical; 198.4 to 208.3 cpu-s |
| Gidney2025 `Counterfactual_q1055k_local` against `vm_local_q1055k_33982b32.json` | every field but `cpu_seconds` and `source` identical, work counters included |
| GE2021 against the recorded verdict | every field but `cpu_seconds` and `source` identical, work counters included; 1,690 cpu-s |
| `dune runtest` in `ftq_vm/ocaml` | 52 rows, 0 failures |

**The pairs of rules 1-5** (12 of the 98) [run]: every violation is counted once, at its line, and
every control gives 0, in D, A, M and AM. On 254 generated cases of `ftq_vm/differential` whose
three forms validate, the looped form's counts are never below the written-out form's (a read
rule is above it in 30 cases: hulls).

**Corpus** (594 listings, 466 validated in each configuration; the findings are the same in the
five configurations) [run]:

| Finding | Listings | Which |
|---|---|---|
| `gate_without_route` | 4 | `MixedFrameOrdering/{fast,slow,sparse_fast,sparse_slow}`: a loop applies `H` to a routed qubit between the route and the `CNOT` |
| `read_before_decode`, `read_unwritten` | 1 | `SelectorTransport/actual`: a guard on two cells nothing writes |
| `syndrome_never_decoded` | 1 | `IdleMaintenance/controls/missing_decode` (a control) |
| `record_overwrite` | 1 | `CompilerSSAIntegrity/duplicate` (a control) |
| `--require-specs` as the default | 360 refused, 106 pass | `MISSING_SPEC` 195, `UNCHECKED_FIELD` 85, `UNCHECKED_SPEC` 42, `SPEC_NOT_CONSTANT` 38 |
| a `#` line | 0 | |

`would_refuse_require_specs` equals the refusal of an actual `--require-specs` run (code and
line) on all 635 listings, the fixtures included [run].

**Paper listings** (their recorded configurations: measured services) [run]:

| | GE2021 | Gidney2025 q1055k (current) | Gidney2025 q1M |
|---|---:|---:|---:|
| `gate_without_route` | 0 | 1,730,438,352,964,800 | 0 |
| `read_before_decode` | 80,825,343,333,376 | 802,716 | 800,644 |
| `read_unwritten` | 1,582,161,768 | 802,716 | 800,644 |
| `syndrome_never_decoded` | 0 | 52,998,961,600 | 0 |
| `record_overwrite` | 542,452,357,638,129,172 | 5,504,447,262,383,040 | 5,490,240,028,781,856 |
| `--require-specs` | `UNCHECKED_FIELD` | `UNCHECKED_FIELD` | `UNCHECKED_FIELD` |
| `#` lines | 0 | 0 | 0 |

Causes:

- **Routes, q1055k.** The 2,400 gate statements of `surfaceRound__Surface`, the data round helper
  compiled without routes under `local-rounds`, times its calls [run]. No other gadget has an
  unrouted gate; q1M keeps both helpers' routes and GE2021 routes every gate: 0. Enforcing rule 1
  refuses the current Gidney2025 point until the VM knows the exemption that L2b proves (a
  declaration in the listing that the VM checks, or the proof recomputed from the code).
- **Decode before a read, GE2021.** `c` (80,823,761,171,608 bits, hulls): resets by measurement.
  `for 0 <= r < 729 every 0 ns: measure basis=X data[q + r] -> c[b + r]` then
  `c[b + r] -> pauli_frame_update Z data[q + r]`, in `spacelikeFirst_cuccaroMAJ`,
  `spacelikeTrip_cuccaroMAJ`, the two `UMA` gadgets and `unaryQROMSegCoh` (lines 26116, 28214,
  31228, 33644, 20614 of the joined listing): a frame update on the raw record of the qubit just
  measured, which no decode reads [run, read]. Enforcing rule 2 refuses GE2021 until such a reset
  is exempt or printed as another statement.
- **`source c` cells.** Gidney2025 (both points): one cell per prime, `recBase + 37*i + 35`, read
  by the frame updates of `gUnloop3Step` (line 360088) and written by no statement. The forward
  loop writes slots 0 to 34; the authored program reads slot `recBase + (W3a-2)*W3b`, which the
  contract of `gUnloop3` declares zero [read]. GE2021: one hull of 1,582,161,768 cells, first line
  20619 (`source c[qecParam64 + 2^d - 2]` in `unaryQROMSegCoh`); the program writes cells of that
  band, but the reads leave their loops as hulls and the addresses are not affine, so the VM
  credits none: an upper bound, not an established violation [run, inf]. Enforcing rule 3 needs a
  decision on `source` cells (the classical-memory model gives them an initial value) and exact
  tracking where an address is not affine.
- **Undecoded syndrome, q1055k.** 199 intervals inside one write port of the program's call (a
  hull of 942,573,648,640 bits), most of them multiples of 15,600 bits (25 rounds of one block);
  the batch-decode point q1M gives 0 and the classical-memory counter gives 0 on both [run]. The
  port comparison cannot tell a band written and not decoded from cells of a write hull that no
  statement writes: not decided. Before rule 4 is enforced it has to be read frame by frame, as
  rules 2 and 3 are.
- **Rewrites.** All three listings reuse record cells: `c` bands of successive cat-check steps in
  one frame, and the `syndrome` band across the rounds of a masked family extraction (GE2021
  `cPrepMasked` and `unaryQROMSegCoh`, lines 14091 and 21065; four such loops in Gidney2025)
  [run]. Counting a rewrite as a refusal refuses every paper listing; the compiler would first
  have to give each write a fresh cell, or the rule be limited to a value that is still to be read.
- **The classical-memory counter and rule 3.** On q1055k `records_read_unwritten` is
  21,138,675,248,276,849 and the finding 802,716: the counter is what the liveness model cannot
  show definitely written (loops whose cells do not tile, guards), a memory charge and not a rule
  [run, inf].
- **`--require-specs`.** All three declare `qubits_min` on `spec program`, which no check reads
  (`UNCHECKED_FIELD`); and they are validated with measured services, which the option refuses
  (`MODE`) [run].

**Open after this step.** The two read rules are upper bounds only under two conventions (a
guarded producer counts as run; a producer port that is a hull counts for all its cells): a
refusal needs definite, exact producers first. Rule 4 is a port comparison. Rule 1 differs from C4
where a call, loop, guard or case stands between a route and its gate (the VM ends only the routes
a child touches). More than 256 needs of a frame leave as one hull, which is why the GE2021
`source c` statements are not told apart.

## 6. Report-only step landed (2026-10-11, `2668c9b8`)

The OCaml VM's verdict now carries `protocol_findings` in every configuration: `gate_without_route`,
`read_before_decode`, `read_unwritten`, `syndrome_never_decoded`, `record_overwrite` (a count and the
first offending line each; what each counts exactly is in `ftq_vm/SYMBOLIC_OCAML.md`),
`would_refuse_require_specs` and `comment_lines`. No existing field, verdict or code changed: corpus
635 listings × 5 configurations identical, 5,436 random runs identical, the three paper listings
identical in every field. A bare `parity bits=N` line is now refused `PARITY` instead of crashing.
The VM has its first OCaml tests: `cd ftq_vm/ocaml && dune runtest` (52 rows; fixtures in
`ftq_vm/ocaml/test/fixtures`), run in CI.

**Corpus (594 listings, 466 validated).** Seven listings have a rule finding (four `MixedFrameOrdering`
routes, one `SelectorTransport` read, the `IdleMaintenance` missing-decode control, one
`CompilerSSAIntegrity` rewrite). Strict defaults: `--require-specs` as the default would refuse 360
(`MISSING_SPEC` 195, `UNCHECKED_FIELD` 85, `UNCHECKED_SPEC` 42, `SPEC_NOT_CONSTANT` 38); no listing
has a `#` line.

**Paper listings.**

| Finding | GE2021 | Gidney2025 q1055k | Gidney2025 q1M |
|---|---:|---:|---:|
| `gate_without_route` | 0 | 1.73e15 | 0 |
| `read_before_decode` | 8.08e13 | 802,716 | 800,644 |
| `read_unwritten` | 1.58e9 | 802,716 | 800,644 |
| `syndrome_never_decoded` | 0 | 5.30e10 | 0 |
| `record_overwrite` | 5.42e17 | 5.50e15 | 5.49e15 |

All three would be refused `UNCHECKED_FIELD` (`qubits_min`) by `--require-specs`.

**Causes, and what enforcing each rule needs first.**

1. *Routes (q1055k).* The 2,400 gates of `surfaceRound__Surface`, the `local-rounds` helper, and
   nothing else. The VM must be given L2b's exemption in a form it can check.
2. *Decode (GE2021).* Resets by measurement (`measure → c[r]`, then a frame update on `c[r]`) in the
   four `cuccaro` gadgets and `unaryQROMSegCoh`. Resets need an exemption or a statement of their own.
3. *Never-written reads (Gidney2025).* One cell per prime (`recBase + 37i + 35`) that `gUnloop3Step`
   reads and nothing writes: the forward loop writes slots 0–34, and the authored contract declares
   the slot zero. Either `source` cells have an initial value by rule, or the program writes the
   cell. GE2021's count is one hull of non-affine addresses, not established as a violation.
4. *Overwrites (all three).* The `c` bands of successive cat-check steps and the `syndrome` band of
   masked family rounds. Enforcing needs record SSA in the compiler, or a narrower rule.
5. *`--require-specs` by default.* The compiler emits `qubits_min`/`runtime_min` that the VM does not
   read: either the VM checks them (the lower-bound port) or the compiler stops printing them.
6. *Undecoded syndrome (q1055k), 5.30e10.* Not decided: the port comparison cannot tell an undecoded
   band from a hull gap. Rules 2 and 3 in general need definite, exact producers before a refusal is
   sound.

Masked slots (F23) are not a cause: no `syndrome` cell appears in the read counts of any paper
listing.

## 7. Enforcement: design input from the Gidney2025 lane (formalrv-e1, 2026-10-11)

1. *Routes.* The `local-rounds` exemption is two facts, and the listing should carry both as syntax
   the VM checks, not a flag it trusts. (a) Inside the helper: every two-qubit gate joins a check
   ancilla of the helper's own requested group to a data site `dbase + i` with `i` in the support of
   the check that ancilla measures, and the code is one planar patch (C4's rule under
   `local-rounds`); it reads only the helper and the code declaration, so the VM can redo it per
   helper. (b) At every call: the argument bound to `dbase` is one whole block of that code (what L2b
   proves); the listing would carry, per call, the family and the block index, and the VM checks the
   linear identity exactly and the index range with its own interval reading; a call it cannot show
   is refused, i.e. the helper keeps its routes. A helper-level mark plus a per-call annotation: new
   listing syntax (printer, VM reader, Lean listing reader). Until then rule 1 is a report on that
   helper.
2. *The never-written cell.* Intended and stated in the source: `gUnloop3Step` reads a boundary
   sentinel one slot above the forward loop's 35; `gUnloop3`'s contract has
   `|0⟩_q[recBase + (W3a-2)*W3b]` in `assumes` and `ensures`, discharged from the program's all-zero
   initial record register. So in the semantics the proofs use a never-written record cell holds its
   initial 0. Missing: the same sentence at the machine level (MachineSpectable, the VM's semantics).
   For enforcement the rule should not vanish with that sentence, since its value is catching a
   wrong address: a read with no producer is refused unless the listing declares the cell initial (a
   declaration the VM counts as a producer at time 0), printed by the compiler only from an explicit
   source statement (a small `.prog`/`.qppm` form matching the contract's `|0⟩`).
3. *Undecoded syndrome on the current point.* Expected to be hull gaps, or streamed decodes not
   credited by the port comparison: `stream-decodes` changes only a decode's kind and time, and each
   band still gets one decode over the whole band. To be settled from the first offending intervals.
4. *Rewrites.* A narrower rule rather than record SSA: the listings reuse bands by design. What
   matters is that no value is lost: a write to a cell starts no earlier than the end of every earlier
   read or decode of it, and a syndrome band is decoded before it is rewritten. The compiler checks
   this as the order of dependent operations (C6); the VM's version should refuse none of the three
   listings, and a refusal would be a finding.
5. *`qubits_min` / `runtime_min`.* Placeholders (`1 total`, `1 ns`) that the direct `.qec` interface
   requires. Port the rule instead of dropping the fields: the VM accepts a declared minimum only
   when its own lower bound supports it (for 1 and 1: an unconditional operation of nonzero duration
   on a qubit) and refuses any other. Then `--require-specs` has nothing unchecked and no paper
   listing is regenerated.

**Proposed order of enforcement.** (A) VM only, no new syntax: the "no value lost" rule (4) and the
supported-minimum rule (5), each reported first on the corpus and the paper listings, then refused.
(B) With a small source and listing form each: the initial-cell declaration (2), a statement or
exemption for resets by measurement (GE2021, rule 2 of §2), the checked `local-rounds` marks (1).
(C) The undecoded-syndrome count (3) is investigated before rule 4 of §2 can refuse.

