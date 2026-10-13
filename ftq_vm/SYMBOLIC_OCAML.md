# OCaml symbolic resource audit

From the repository root:

```powershell
python -m ftq_vm run-symbolic PATH.sysprog --json
python -m unittest ftq_vm.test_resource_paper_scale
dune runtest --root ftq_vm/ocaml
```

The launcher incrementally builds `ocaml/resource_vm.ml` with Dune in its own
project. It uses the active OCaml installation (or a local Windows opam switch).
The build requires the OCaml `zarith` library for exact RSA-size algorithm
parameters. The native executable is also directly usable:

```powershell
ftq_vm/ocaml/_build/default/resource_vm.exe PATH.sysprog --json
```

**Engine VM (2026-09-29).** `ocaml/resource_vm.ml` and `ocaml/symsum.ml` are the engine VM
developed in `compiler/_scratch/vm_bigint/v44` (history and rules in
`docs/design/DECLARED_TRIP_CLOCKS.md`, steps A–Y5). It keeps this VM's command line and reports
and adds exact big-integer arithmetic throughout; listing tables, declared `step` loops, `case`
and `Σ` sums; parametric call summaries with deferred disjointness obligations; residue-class
and region partitions of loops; and triangular-loop cuts. The replaced file is backed up in
`compiler/_scratch/vm_bigint/canonical_backup_20260929/`. Against it, the OCaml-VM tests show no
regression; five tests whose expectations encoded the old VM's limits (32-region split limit,
partition limit, native-integer overflow) now check against the literal VM instead.

**No Lean or compiler library is loaded.** OCaml reads the current `.sysprog`
text directly. Python only locates/builds the executable, records SHA-256 input
provenance, and formats its result. `run-sysprog` still selects the separate,
detailed Python VM; that implementation is the small-instance comparison oracle.
This OCaml VM is the evaluator of record (owner decision 2026-10-10): paper verdicts take its
output only. The Python VM is to be retired once the rules only it checks are ported here
(owner decision 2026-10-11).

## Separate execution inputs

Generated programs can receive their missing scalar and table values without
editing a compiled stage:

```powershell
python -m ftq_vm run-symbolic PATH.sysprog --inputs execution.witness --json
```

The input file has one binding per line. Scalar bindings use `n=3`; finite
tables use `T=[2,7,3]`. Blank lines and `#` comments are permitted in this input
file. Values are explicit decimal natural numbers, not formulas. Duplicate bindings,
empty scalar values, negative entries and entries outside supplied table bounds
refuse. External scalars and in-file witness scalars together must bind exactly
the declared parameters; an external binding cannot override an in-file witness.
The launcher hashes the program, executable and execution-input file before and
after evaluation, using streamed reads even for large generated programs.

The native evaluator implements existing `T[index]` and `tablemax(T, bound)`
expressions. The maximum covers indices `0 <= index < bound` and is zero for
an empty prefix. It checks every supplied entry needed by a nonempty prefix;
tables need not be monotone. Concrete reads and affine table segments evaluate
exactly. Nonuniform reads depending on one loop index split the interval into
exact regions under the existing 256-region limit. Unsupported multiple-index
cases and exhausted limits refuse. Conservative table intervals may bound an
optional zero/one loop; they never supply approximate physical addresses.
Empty loop bodies do not acquire eager table reads.

For a universal guard bound, `T=bound[1000000000000,0,1]` declares an extent
and inclusive value bounds instead of a concrete table. This input represents
**every** table within that domain. It is usable only to bound optional zero/one
loops with identity-closed storage boundaries. Exact addresses, timestamps,
allocation quantities and ordinary repetition counts cannot be obtained from
such a table. Every potentially accessed index must fit its declared extent.
The result lists these assumptions in `universally_bounded_tables`; it does not
claim to have executed a particular table or verified a table-generation formula.
The native and concrete-array/literal oracles agree on bounded regression cases;
the detailed Python VM does not parse this additional native input format.

This adds a VM input interface, not a QParamQEC primitive. The detailed Python
VM does not read these table inputs; regression comparisons use separately
authored concrete programs as its oracle. Tables contain classical execution
data, not unchecked resource costs. Ordinary capacity, allocation, lifetime and
gadget-span checks still apply.

## Meaning of the result

The default result `RESOURCE_VALIDATED` means the resource upper bounds for the
**printed schedule** fit its machine capacities and program upper budgets, with
allocation/release identities and exclusive qubit use checked compositionally.
The report includes the machine with explicit
units, the peak physical-qubit bound, the reservation horizon in ns, all six
service reservations, and summary/operation counts.

This deliberately narrower audit does **not** establish quantum correctness,
route-before-gate causality, classical record SSA, declarative protocol
interfaces, or a lower bound. Routes, producers of record reads, undecoded
syndrome and record rewrites are counted, not enforced: see
[Protocol findings](#protocol-findings-report-only). Record timing is checked (below); it is not a
proof of record SSA or of complete classical causality. Operand
grammar, register kinds and bounds, measurement outputs, magic-state names and
decoder round counts are checked. Straight-line root programs additionally get
an interval lifetime check: wrong releases, missing/duplicate allocations,
retired SSA identities, premature releases and overlapping wire use are rejected
without enumerating qubits.

Calls and supported loops export checked interval contracts: required live
inputs, exact returned/consumed allocations and private identity footprints.
Call inputs are exclusively borrowed over their use windows: each piece of an
input is reserved from its first to its last use inside the callee, and a piece
without a resolvable window is reserved for the whole call. Overlapping loop
trips may share an input only when they use it at disjoint times; pieces of
different affine shapes need disjoint whole-loop hulls (`LOOP_BORROW_OVERLAP`).
Repetitions must have disjoint private identities; transferred loop allocations
must form exact contiguous ranges.

Record timing: a record read (frame update, guard, parity, decode input) must
start no earlier than the completion of every other action writing an
overlapping bit (`RECORD_NOT_READY`), and a value read (anything but a decode's
own input) no earlier than the completion of every decode of that bit
(`RECORD_UNDECODED`). A parity family `⊕ v < n . (bands ∧ mask)` reads exactly
the bits its mask selects (at most 4096 terms; otherwise its read hull).
Summaries export their external reads and their last writes/decodes with
times, so the check composes through calls and guards. For overlapping loop
trips, trip `k+j` must read after trip `k` completes the same bits
(`LOOP_RECORD_NOT_READY`).

Maintenance and decoding: `spec maintenance` with `block_qubits`,
`measure_qubits`, an optional `round` and the service fields declares one
maintained block. `request_ancilla ... patch` / `release_ancilla ... patch`
allocate whole blocks and charge their measure qubits and service load while
live; a patch may not outlive the frame that allocated it
(`MAINTENANCE_RETAINED`). With the spec present the data register is
maintained for the whole program. `decode_syndrome ... streamed` decodes
records as they arrive (no `input_ns=`, no classical-bandwidth charge at the
decode); `window_ns=` gives its arrival window. The optional machine field
`decoder_bandwidth` (bits/us) bounds decoder throughput: a non-streamed decode
must read its bits within its span (`DECODER_THROUGHPUT`), and a streamed
decode's latency grows by the backlog beyond its window (or rounds × `round`).

Magic states: `request_magic` accepts `state=|T>`, `state=|CCZ>` and `state=|AutoCCZ>`. The
factory contract follows the state: `spec factory_autoccz` for `|AutoCCZ>` (required, no
fallback), `spec factory_ccz` for `|CCZ>` when the listing declares one, and `spec factory`
otherwise. Guards must have closed ownership boundaries, even when a
storage exchange would have zero net qubit count. Unsupported cases fail;
they are not silently accepted. Factory internal resource costs remain the
explicitly authored factory contract, as in the detailed Python VM.

Retained self recursion is supported when one fixed scalar position strictly
decreases along the whole active call chain. The native evaluator requires a
concrete native-range natural value at every edge; changing the decreasing
coordinate between edges is insufficient. Mutual recursion and more than 256
active calls refuse. Every child still undergoes the ordinary span, ownership,
capacity and budget checks. This is executable resource admission, not a
termination proof in Lean. Constant scalar loop selectors are evaluated exactly
before an optional-region bound is considered.

For nonlinear multiplication of loop-dependent indices, an interval of 2–32
iterations may be bisected into exact regions. Each region undergoes the same
ownership, SSA-identity, capacity and budget checks. Failed attempts roll back
temporary actions and inferred declarations, but count toward the structural
work limit. Larger unsupported intervals still return `NONUNIFORM_LOOP`;
sampling is never used to admit an interval.

`--bounds-only` is an explicitly conditional mode. Its `RESOURCE_BOUND` result
does not establish general allocation admission and reports
`full_resource_validation: false`. The Python library helper `symbolic.run`
retains its historical conditional default; use `validate_resources=True` in
audit scripts. Both command-line entry points default to validated resources.

Gadget service contracts are checked against body-derived envelopes, then
reserved over the whole call. Missing service contracts are inferred from the
body. Runtime budgets are checked. The gadget's `qubits` field includes borrowed
wire footprints and is checked in the default resource validation mode.
Physical program memory is instead calculated from initial data plus explicit
private allocation/release counts and full-call private peaks. This prevents
adding a callee's borrowed data on top of the same caller data.

`runtime_upper_bound_ns` includes declared call spans. It is not necessarily the
last primitive's finish time. It is not an optimal schedule or evidence that a
paper's claimed runtime is impossible. Guarded regions use their all-taken upper
bound; corresponding dynamic instruction/call counts are upper bounds too.
Lower-bound fields in a spec are not checked by this mode.

Use `--paper-profile PROFILE --qec FILE.qec --compilation-receipt RECEIPT.json`
when requesting a paper result. This checks Library-backed code roles, workload
parameters and compilation provenance first. Missing/mismatched inputs return
`PAPER_INPUT_MISMATCH`. Even matching inputs cannot promote an incompletely
validated resource bound: that returns `RESOURCE_VALIDATION_INCOMPLETE`.
The gate validates necessary input conditions; it is not a semantic verifier for
the QEC implementation or a proof of the compilation receipt's claims.

## Protocol findings (report only)

Every verdict carries `protocol_findings`: rules of the retired Python VM that this VM does not
enforce (owner decision of 2026-10-11,
[the rule-by-rule investigation](../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)). They are
counted in every configuration. Nothing in the object refuses, and no check reads it: every other
field, verdict and code is what it was. A refusal and `--bounds-only` give `complete: false` and
null counts (the rules are read by the allocation and record checkers, which did not finish).

| Key | What is counted | Bound when the program has a loop, guard, case or call |
|---|---|---|
| `gate_without_route` | executions of a two-qubit gate with no live, completed route of its own frame over every operand | `upper` |
| `read_before_decode` | record bits a parity, frame update or guard reads with no earlier decode (or parity output) | `upper` |
| `read_unwritten` | record bits read with no earlier write | `upper` |
| `syndrome_never_decoded` | syndrome-register bits whose last write no decode follows | `upper` |
| `record_overwrite` | record bits outside `source` registers written again | `frame_sum` |
| `record_rewritten_before_read` | record bits outside `source` registers read after something written later in the program has written them again | `frame_sum` |
| `would_refuse_require_specs` | the code and line `--require-specs` would refuse with, or `null` | |
| `comment_lines` | lines of the listing that hold a `#` (the VM drops the text from it on) | exact |

Each rule gives `count`, `first_line` (the least line of a counted finding, `null` at 0), `bound`
and `first`. A program that is one straight line of statements is compared cell by cell and every
`bound` is `exact`. Otherwise the bounds are those of the table; the frames and the rules are
described below the next table.

`first` is the first item of `first_line`, so that a count can be traced to the listing; `null` at
count 0. A part that does not apply is `null`.

| Key | Meaning |
|---|---|
| `line`, `unit`, `statement`, `callee` | the statement at `first_line`: its line, the gadget that holds it (or `program`), the listing line without its time stamp (at most 240 bytes), and the gadget it calls when it is a call |
| `register`, `address`, `bits` | the first offending cells, in the listing's operand syntax `reg[lo:hi]`, as the frame that counts them holds them: numbers at program scope; inside a body, a loop's binder and, where the gadget was walked for all arguments, its formals. For `gate_without_route`: the gate's operands and `qubits` |
| `operand` | the statement's own clause that names the cells, as written (the port's shape inside its gadget) |
| `via` | for cells of a statement inside a gadget that are counted at program scope (the read rules): the program statement they came through (`line`, `statement`, `callee`) |
| `port` | for cells of a call's or loop's port: the whole port (`address`, `bits`) |
| `inside` | another statement the cells originate at, when the VM keeps it (`line`, `unit`, `statement`, `operand`) |

The VM keeps the originating statement of a read (the read rules give it as `line`, with `via`);
it does not keep where the cells of a write port come from, so a call-level `record_overwrite`
names the call, its callee and the cells, and `inside` is `null`.

Where the program has a loop, guard, case or call:

* **Frames.** A frame is the program body, a gadget body, or the body of a loop, guard or case arm.
  Its events are its own statements and, for each child (call, loop, guard, case), the child's
  ports: hulls of the cells the child reads and writes, with times.
* **`gate_without_route`** is rule C4 of the staged compiler (`Sysc_check.syscalls`) read on a
  frame's own statements, in the frame checker's event order. A route statement is live from its
  start. A later route statement that names one of its qubits, an allocation or release of one, or
  a child that uses one ends it. A gate is counted unless one live route, complete by the gate's
  start, holds every operand (a containment that cannot be shown counts). A frame's count is taken
  times the calls and trips that run it, with guards as taken and the larger of two alternatives.
  Two differences from C4: C4 reads source order and ends every route at any call, loop, guard or
  case; and C4 exempts the gates of a `local-rounds` round helper, which the VM cannot recognise,
  so such gates are counted.
* **`read_unwritten`, `read_before_decode`.** A read's cells, less the cells that other statements
  and children of its frame produce (same register and address shape, issued by the read's last
  time and complete by its first), leave the frame as a *need*, which the enclosing frame compares
  with its own producers, up to the program. The count is the cells of the needs left at program
  scope; `registers` splits it by register. Producers are writes for `read_unwritten`; decodes and
  parity outputs for `read_before_decode` (a parity writes decoded values). A loop's need leaves as
  the hull of its cells over the trips, except that a producer of the same body with the same
  shape and stride, complete in time, answers the later trips and leaves the need on the first
  trips only. More than 256 needs of a frame leave as one hull per register and shape. These are
  upper bounds under two conventions this VM already uses for resources: a producer under a guard
  or in a case arm counts as run, and a producer port that is a hull (a loop whose trips' cells
  leave gaps, a group of more than 4096 pieces) counts for every cell of the hull. A cell that is
  written again keeps the credit of an earlier decode (see `record_overwrite`). Cells of a
  `source` register are counted like any other here, although the classical-memory model gives
  them an initial value; `registers` shows them apart.
* **`syndrome_never_decoded`** is read frame by frame, as the read rules are. A write to the
  syndrome register is *pending* until a decode reads its cells: its cells, less the cells that
  decode inputs of other statements and children of its frame hold (same register and address
  shape) whose read is not before the write's completion (for a child's port: whose last read),
  leave the frame as a need, which each enclosing frame compares with its own decodes, up to the
  program. The count is the cells of the needs left at program scope; `first_line` is the least
  line of a write statement among them, and `first` gives its `via`. A loop's pending write
  leaves as the hull of its cells over the trips, from the first trip's write to the last trip's
  completion; where a decode of the same body with the same shape and stride reads the cells on a
  later trip, in time, it answers the earlier trips and the need leaves on the last trips only.
  Two things are meant to keep what a summary holds small, since a summary is kept for every
  cached instance of a gadget (the measured cost is in the investigation, section 9.3). Needs of adjacent cells leave a frame as one need, from the earliest start to the
  latest completion. And a frame in which no decode reads a syndrome cell keeps no need at all:
  every syndrome write of it is pending, which is its write port, so it leaves a one-word mark,
  and the frame that does hold a decode reads the marked child's pending writes from the child's
  write port (a round helper, and a loop of rounds, are such frames).
  A frame's 256 needs and the two conventions are those of the read rules (a decode under a guard
  or in a case arm counts as run; a decode port that is a hull counts for all its cells), so the
  bound is `upper` in the same sense; a pending write of a loop whose trips leave gaps is counted
  with the gaps. A cell that is written, decoded and written again is counted: the last write
  needs a decode (the Python VM's `PENDING_SYNDROME`). A streamed decode is a decode read at its
  statement's time, the end of its window, and answers like any other.
  `syndrome_bits_written` and `syndrome_bits_decoded` are the syndrome-register bits that
  statements write and that decodes read, counted per execution as the opcode counts are (guards
  as taken, the larger of alternatives): an independent sum, with no ports in it. A listing that
  decodes every syndrome bit once has the two equal.
  Until 2026-10-11 the rule was a comparison at program scope, without times, of the program's
  write ports with its decode-input ports (`bound: ports`, `first_line` the program statement). A
  write port that had become a hull (a group of more than 4096 pieces) then counted every cell of
  the hull that no decode piece held, whether or not a statement writes it: 52,998,961,600 on the
  Gidney2025 current point, where the frame-by-frame count is 0
  ([the investigation, section 9](../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)).
* **`record_overwrite`**: bits that two statements or children of one frame both write (same
  address shape; each bit once per further writer), and bits a loop body's write port writes again
  on a later trip (stride below width). Summed over walked frames times calls and trips
  (`frame_sum`: not a bound; writes of different address shapes are not compared).
* **`record_rewritten_before_read`**: a read that sees a value written by a later part of the
  program. The listing gives every statement a time, and the other record checks ask only that
  a producer issued by a read is complete by it; they do not ask which producer the read means.
  In the order the program is written in, a read means the last value written before it. Where
  the schedule lets a later statement, a later child or a later trip of a loop write the same
  cells before the read, the read sees that value instead: three trips a microsecond apart that
  each measure into `c[0]` and read it five microseconds after their start pass every other
  check, and the first two reads see the last trip's measurement. Counted in two places. In a
  frame, whose statements and children are numbered in the order they are written in: the
  read's cells whose last write complete by the read is a later one's, and for a value read
  also those whose last decode complete by it is a later one's (writes and decodes are compared
  apart: an earlier statement's decode that completes after a later statement's write does not
  hide that write). A producer written before the reader is credited only where it is a
  statement of the frame (exact cells and time); a later child counts with the hull of its port
  and its latest completion. In an `every` loop: per read port of the body and per trip, the
  cells that a write port (for a value read also a decode port) of the same address shape
  holds on a later trip that is complete by the read, each cell once, whatever the strides. A
  step loop's trips follow one another. Summed over walked frames times calls and trips
  (`frame_sum`): on a program of statements it is the definition cell by cell; a child's read
  port is one read (its cells count once), and hulls make the count lean up (two loops on
  interleaved cells count though no cell is written twice). Cells of two address shapes are not
  compared: `pairs_not_compared` counts the pairs of a read and a group of producers of another
  shape that the bounds do not show apart, in every frame walked; above 0 the count may miss
  reads, and `FORMALRV_VM_FINDINGS_TRACE=1` names the pairs. With `--no-record-order` the count
  and nothing else of the verdict depends on any of this. Cases:
  `test/cases/record_rewrites.cases`, `record_rewrites_review.cases`.
* **The rule of record order** (the default; `--no-record-order` leaves the count above as a
  report): a read must see the last value written before it in the order the program is
  written in. A frame in which the count is above 0 is refused
  (`RECORD_REWRITTEN`). A loop in which it is above 0 across trips, or whose ports of two
  address shapes cannot be compared, is cut in two, down to single trips, which the frame
  compares as it does written-out statements (more than 4096 trips: `LOOP_RECORD_REWRITTEN`).
  Pairs of two address shapes are decided: where a parameter (a gadget's formal) is in the
  difference of the two addresses, the read and each later producer complete by it are taken as
  apart under an obligation, cell range by cell range, the one the record checks defer for a
  producer in progress; it is checked where the formals are numbers, and where it fails the
  summary is not used and the gadget is walked with the numbers, every address then of one
  shape. Where only loop indices are in the difference, the loops that own them are asked to
  partition; with nothing to ask the frame is refused. Refusals that the rule makes without a
  rewritten read, known and accepted: a later child's port is a hull with one completion time
  (interleaved cells of two loops), and a child is not credited with a later write of its own.
  The rule rests on the order statements are written in: a listing whose statements are not
  written in the order of the program they schedule can be refused though every read sees the
  value it should.
* **A port's hull** (a covered read's port, a group of more than 4096 pieces) ends at the last
  cell of its pieces, also where every piece's constant part ends below 0, as in
  `c[8*S + r - 8]`: a loop in which every trip reads only the cell it wrote is validated
  (`test/cases/record_port_hulls.cases`).
* **`would_refuse_require_specs`** is the first refusal that the checks of `--require-specs` reach
  in this run, which is the same walk up to that point. With `FORMALRV_VM_ACTUAL_SERVICES=1` it is
  `MODE`. Where the option's refusal is raised inside a walk that a caller answers with another
  walk, the option's own run goes on and may end elsewhere; on the repository's listings the two
  agree (see the investigation).
* **`untracked_ports`** counts needs dropped where a site could not be moved or compared; above 0
  the two read counts may miss reads.

`FORMALRV_VM_FINDINGS_TRACE=1` prints the needs left at program scope and the lines of the
per-frame findings on stderr (diagnostics; no field depends on it).

## Tests

`dune runtest --root ftq_vm/ocaml` builds the VM and runs `test/vm_verdicts` (OCaml, standard
library only), which compares fields of the VM's verdict on each listing with what is written
down for it:

- `test/expected.tsv`: one row per run of a fixture listing of `test/fixtures`.
- `test/cases/<subject>.cases`: listings and cases. A listing is written in the file or names a
  committed listing (`listing NAME from PATH`, a file or a stage folder); a case is a listing
  with line changes and the expected fields. The format is described at the top of
  `test/vm_verdicts.ml`. The 2,281 cases of 2026-10-11 are the listings the Python VM's tests
  ran (`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`, section 8), each with this VM's
  verdict; where the Python VM judged differently the case has a `note`. Nineteen further cases
  hold the listings that three deleted Python audit drivers ran this VM on
  (`cainxu_code_blocks`, `resource_paper_scale`, `system_symbolic`).

`vm_verdicts ... --actual` prints the `expect` line the VM gives each case now, for a change that
is meant to move verdicts.

`test/vm_equiv BASE CAND [--corpus ROOT] [LISTING ...]` is the gate of a change that is not meant
to move one: it runs two builds of the VM on the same listings (five configurations) and requires
the same exit code and the same verdict, field by field, apart from `cpu_seconds`, `source` and
the work counters; `--ignore FIELD` names a field that is meant to differ, and the summary says
so. Its usage is at the top of `test/vm_equiv.ml`; `dune runtest` runs it on the built VM against
itself. New VM tests go to these two places (owner rule of 2026-10-11:
checkers and their tests are OCaml).

## Resource rules

* Initial physical data is resident. Declared ancilla/record sizes are SSA address
  spaces, never simultaneous storage counts. Preparation allocates its count at
  entry. Factory workspace is allocated at request and retained until explicit
  release. Factory **slots** are released when the production interval ends.
* Every timing comes from the machine. No independent QEC cycle or factory tile
  count is introduced.
* Services use half-open intervals; adjacent finish/start events do not overlap.
  Explicit allocation/release actions at the same timestamp preserve source
  order. Allocating a new batch before releasing the old batch charges their
  temporary simultaneous residency; this differs from service-slot endpoints.
  Preparation of `N` qubits in `D` ns reserves `ceil(1000*N/D)` qubits/us.
  Routing and explicit classical traffic use the same dimensional rule.
* A sized decoder has `input_ns + decoder_latency_ns` duration. Its classical
  rate uses `input_ns`; the rate and one decoder slot remain reserved over the
  whole job, matching the current strict VM's convention.
* Simultaneous service demands add, including factory internal gates, decoders,
  classical bandwidth and routing bandwidth. Bandwidth is never averaged over
  the whole program to hide an overloaded interval.
* A call reserves its private peak and six service bounds throughout its span.
  Returned private storage stays charged after return. Call summaries are cached
  for the same complete abstract parameter environment, independently of call
  start time. Translation-dependent environments may currently require separate
  summaries; the cache does not speculatively erase address arguments.
* A resource-uniform loop is evaluated once. An iteration interval of width `D`
  repeated `N` times with period `P` has at most `min(N,ceil(D/P))` overlapping
  copies (`N` if `P=0`). Each service peak is multiplied by that bound. Retained
  storage accumulates, and releases may be conservatively delayed to region end.
  The first event's offset is excluded from `D`, so a late loop does not invent
  concurrency. Nested loops use the same rule.
* Loop-dependent natural subtraction can partition a loop at an affine boundary.
  Batched preparation is therefore one full-batch region plus its short final
  batch. This is algebraic partitioning, not a sample of iterations. Optional
  loops with a trip count bounded by zero and one use an all-taken envelope when
  the body's storage boundary is closed. This covers two-index maintenance
  exclusion masks without splitting their iteration space. Limits on
  partition count, source-summary work, and checked integer arithmetic produce
  explicit errors rather than wraparound or silent fallback.

## Errors and limits

Algorithm scalar constants use exact arbitrary-precision naturals: RSA moduli,
large intermediate powers and bit masks can cross gadget boundaries without a
small substitute witness. Optional RSA bit-selection loops use conservative
interval bounds and remain compressed. The arithmetic limit is one million
bits per constant. Physical quantities, timestamps and affine address
coefficients still require checked native integers; an oversized result is an
explicit refusal. Finite table inputs use the interface above; absent tables
and out-of-range reads return `TABLE_INPUT` and `TABLE_BOUNDS` respectively.

`QUBIT_CAPACITY` for initial data is a direct capacity violation.
`CAPACITY_NOT_ADMITTED` or `GADGET_PROFILE_NOT_ADMITTED` means a **conservative
reservation** does not fit. It can reflect actual overload or loose envelopes;
it must not be described as proof that every schedule fails. `PROGRAM_BUDGET`
similarly rejects a bound that cannot establish the written upper spec.

`IMPLEMENTATION_REQUIRED` rejects opaque `idle_extract` and `ppm_rotate` rather
than assigning zero cost. Other explicit errors cover absent quantities,
unbound parameters, missing tables, nonlinear or otherwise nonuniform loop
costs, unsupported conditional storage transfers, recursive calls, arithmetic
overflow, allocation-count imbalance, and private-storage leaks. The current
engine is not a universal symbolic solver for arbitrary loop bodies.

Changing machine parameters rechecks the same printed schedule. The evaluator
does not retime it; rescheduling still belongs to the compiler. Rejected spans
or budgets after a latency change require a revised schedule/specification.

## Measurements on existing inputs

Validated resource measurements on this workstation, held as cases of
`ftq_vm/ocaml/test/cases/system_symbolic.cases`, are:

| Input | Upper qubits | Reservation horizon | Evaluation wall time |
| --- | ---: | ---: | ---: |
| Synthetic nested trillion-iteration test | 2 | 3,300,000,000,000,000 ns | about 0.1 s |
| Actual distance-27 GE2021 readout component | 2,871 | 116,787,945 ns | about 0.3 s |
| Actual one-active-bit GE2021 masked component | 4,604 | 268,775,085 ns | about 1 s |

The stress test represents 9 trillion instructions and 4 trillion calls through
15 visited syntax nodes. On the masked component
(`FormalRV/Examples/GE2021Masked/contracted.sysprog`) the VM gives 4,604 qubits, the
268,775,085 ns reservation horizon, 4,452,382 instructions and 733 calls, the figures
the Python VM had given for the same source; a case of
`ftq_vm/ocaml/test/cases/symbolic_summaries.cases` pins them. The VM validates the
masked component and counts nothing in its report-only `protocol_findings`
(`system_symbolic.cases`).
The masked component still costs substantially more to validate than the readout:
154,060 summary nodes and 28 address-dependent gadget instances are visited.
The same input previously took about 51–55 seconds; its resource bounds and
checked ownership conditions are unchanged by exact interval compaction.
These measurements do not establish paper-scale performance for arbitrary inputs.

The three old paper snapshots were deleted because they used provisional
distance-3 architectures and unlike workload witnesses. The paper-input gate
now reports the absent full implementations explicitly. It does not substitute
a different code or infer admission from a matching header.
No full-paper runtime or comparison factor is justified yet. The
successful GE2021 entries above are explicitly **components**, not the complete
RSA-2048 program.

`FormalRV/Audit/Resource/PaperInputs/GE2021/ResourceScale` adds a **distance-27,
RSA-2048-width readout**: 4,250 layout slots, 3,098,250 resident data qubits, and
approximately 2.97 trillion instructions represented by a symbolic bound. The
workload is derived from the original Library estimator, with 38 padding bits
and 1,062-bit runway pieces. The validated bound is 3,098,934 qubits and
174,536,864,438,750 ns. Compositional resource validation takes about half a
second without expansion. Six capacity mutations on this same input are
rejected (`ftq_vm/ocaml/test/cases/resource_paper_scale.cases`). It remains a
standalone component, not the full paper.

`ftq_vm/ocaml/test/cases/call_loop_ownership.cases` holds the validated path on 30
deterministic randomized nested-call cases (the comparison with the Python literal VM
was made when the cases were written; the 14 hand-calculated listings are cases of
`sysprog.cases`). Negative controls cover borrowed-wire overlap, private SSA
reuse, wrong returns/releases, understated gadget budgets, premature use and
conditional allocation exchanges. The existing capacity/latency mutation suites
remain applicable. These are engineering validation tests, not a formal proof
of the OCaml checker.

`compiler/bin/qec_data_probe` (command in
`FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/README.md`) additionally follows a selected
unconditional path through the **full regenerated distance-27 QEC source**.
This separate compiler-based preflight gives a necessary dense resident-data
capacity, without compiling or running the remaining circuit. It is explicitly
not a positive SysProg admission result or a full-program runtime estimate.

The actual Cain–Xu LP24/BB18 code extraction audit is in
`FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/README.md`. It includes
complete physical check matrices and logical bases, direct native compilation,
repeated-loop admission and invalid-input controls; the BB18 listings and their seven
controls are cases of `ftq_vm/ocaml/test/cases/cainxu_code_blocks.cases`.
Full three-paper status and the broader test-suite failures are
recorded in `FormalRV/Audit/Resource/PaperInputs/OCAML_RESOURCE_STATUS.md`.
