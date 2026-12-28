# The resource VM: reference

[VM overview](README.md) · [Machine fields](../MachineSpectable.md) · [Design documents](../docs/README.md)

`ocaml/resource_vm.ml` with `ocaml/symsum.ml` decides whether the printed schedule of a `.sysprog` listing
fits its declared machine. The [overview](README.md) covers building, options, exit codes, the resource model
and the instruction table. This page covers what the overview leaves out: parameter values, how loops, calls
and guards are summarised, when a record may be read, and the protocol findings of a verdict.

The VM reads the listing's text. It loads no Lean and no compiler library, uses exact integers of any size,
and never samples: a shape it has no rule for is refused.

## Separate execution inputs

A listing may leave parameters and tables open. Their values come from an input file, so that a compiled stage
is never edited:

```sh
ftq_vm/ocaml/_build/default/resource_vm.exe PATH.sysprog --inputs execution.witness --json
```

The file has one binding per line. Blank lines and `#` comments are allowed in it.

| Binding | Meaning |
|---|---|
| `n=3` | The value of a parameter, a decimal natural number |
| `T=[2,7,3]` | An explicit table of at most one million entries |
| `T=bound[1000000000000,0,1]` | Every table with this extent whose entries lie between the two bounds |

The bindings of the file and the listing's own `witness` together must give each declared parameter exactly one
value. A duplicate binding, a negative entry, an index outside a table and an entry outside the table's declared
bound are refused.

A listing reads tables by `T[index]` and `tablemax(T, bound)`, the maximum over `0 <= index < bound` (0 for an
empty range). A read at an index that varies with a loop cuts the loop into parts on which the value is exact.
A bounded table may only decide a trip count, a loop step or a `case`, and is charged at its upper end
([Values the resource VM knows only by their bounds](../docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md)). The
verdict lists each one in `universally_bounded_tables`: it holds for every such table, and says nothing about
whether a table-generation formula stays within the bounds.

## Loops, calls and guards

The VM walks each loop body and each gadget body once and keeps a summary: its span, its storage and service
demand over time, the qubits it borrows and returns, and the record bits it reads, writes and decodes, with
their times. The enclosing frame works with the summary. A *frame* is the program body, a gadget body, or the
body of a loop, guard or case arm.

**Loops.** The trips must allocate disjoint private identities, and the allocations a loop hands on must form
one contiguous range. Trips that overlap in time may share an input only when they use it at disjoint times
(`LOOP_BORROW_OVERLAP`). Where a body is not uniform in the loop index, the loop is cut into regions, down to
single trips if needed, and each region passes every check. A loop of `n` trips is cut into at most
`max(256, 2n + 1)` regions (`PARTITION_LIMIT`); a loop with no closed form is refused with `NONUNIFORM_LOOP`.

**Calls.** A call reserves its declared services over its whole span, after they were checked against the
gadget's body. Without a declared service contract the body's demand is used, and `--require-specs` refuses
such a call. Each piece of a borrowed input is reserved from its first to its last use inside the callee. Private
storage is counted from the allocations themselves, so a caller's qubits are not charged twice.

**Recursion.** A gadget may call itself when one argument, always the same one, is a number and strictly decreases
along the whole active chain. Mutual recursion and more than 256 active calls are refused.

**Guards and cases.** A guard is charged as taken, a `case` as the largest of its arms. A body that may not run must
close its own storage (`GUARD_RETURNS_STORAGE`, `CASE_RETURNS_STORAGE`), also when an exchange would leave
the number of qubits unchanged.

**Budgets.** `runtime_upper_bound_ns` includes the declared spans of calls, so it can lie after the last
operation. Instruction and call counts take every guard as taken. The lower-bound fields of a specification are
not checked.

**Magic states.** `request_magic` follows the factory contract of its state: `spec factory_autoccz` for `|AutoCCZ>`
(required), `spec factory_ccz` for `|CCZ>` when the listing declares one, and `spec factory` otherwise. The cost
inside a factory is the authored contract, not something the VM derives.

**Maintenance and decoding.** `spec maintenance` declares one maintained block (`block_qubits`,
`measure_qubits`, an optional `round`, services). Then the data register is maintained for the whole program,
`request_ancilla ... patch` and `release_ancilla ... patch` allocate whole blocks with their measure qubits, and a
patch may not outlive the frame that allocated it (`MAINTENANCE_RETAINED`). `decode_syndrome ... streamed` decodes
records as they arrive ([Streamed decoding](../docs/design/STREAMED_DECODE.md)). With the machine field
`decoder_bandwidth`, a decode must read its bits within its span (`DECODER_THROUGHPUT`), and a streamed decode
that falls behind takes longer by its backlog.

## When a record may be read

| Refusal | Rule |
|---|---|
| `RECORD_NOT_READY` | A read starts after every write of its bits that was issued before it has completed |
| `RECORD_UNDECODED` | The same for decodes, when the value of the bit is used (parity, frame update, guard) |
| `LOOP_RECORD_NOT_READY` | The same between two trips of a loop, where cutting the loop does not settle it |
| `SOURCE_RECORD_UNWRITTEN` | A `source` cell is not read before the only writes of it |
| `RECORD_REWRITTEN`, `LOOP_RECORD_REWRITTEN` | The rule of record order, below |

A parity `⊕ v < n . (bands ∧ mask)` reads exactly the bits that its mask selects, up to 4096 terms; above that it
reads their hull. The first three rules are described in
[When a record may be read](../docs/design/VM_RECORD_READINESS.md), the fourth in
[Source records](../docs/design/VM_SOURCE_RECORD_ORDER.md).

**The rule of record order.** A read must see the last value written before it in the order the program is written in.
The first three rules do not ask which write a read means. Three trips a microsecond apart that each measure into
`c[0]` and read it five microseconds after their start pass all of them, although the first two reads see the last
trip's measurement. The rule refuses such a frame with `RECORD_REWRITTEN`. A loop in which it happens across trips is
cut down to single trips, and with more than 4096 trips it is refused with `LOOP_RECORD_REWRITTEN`. Two addresses that
differ through a gadget parameter are assumed apart, and the assumption is checked with numbers at every use of the
summary. `--no-record-order` turns the refusal off and leaves the count `record_rewritten_before_read`.

The rule refuses some correct listings: the cells of a loop count as one range with one completion time, a child
frame is not credited with a later write of its own, and a listing whose statements are not written in the order of
the program they schedule can be refused although every read sees the value it should.

## Protocol findings (report only)

Every verdict carries `protocol_findings`: counts of protocol rules that the VM does not enforce
([the rules in detail](../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)). No check reads them, and they never
change a verdict. After a refusal, and with `--bounds-only`, they read `complete: false` with null counts.

| Key | What is counted | Bound when the program has a loop, guard, case or call |
|---|---|---|
| `gate_without_route` | executions of a two-qubit gate with no live, completed route of its own frame over every operand | `upper` |
| `read_before_decode` | record bits that a parity, frame update or guard reads with no earlier decode (or parity output) | `upper` |
| `read_unwritten` | record bits read with no earlier write | `upper` |
| `syndrome_never_decoded` | syndrome bits whose last write no decode follows | `upper` |
| `record_overwrite` | record bits outside `source` registers written again | `frame_sum` |
| `record_rewritten_before_read` | record bits read after something written later in the program has written them again | `frame_sum` |
| `would_refuse_require_specs` | the code and line that `--require-specs` would refuse with, or `null` | |
| `comment_lines` | lines of the listing that hold a `#` | exact |

Each rule gives `count`, `bound`, `first_line` (the least line of a finding, `null` at 0) and `first`. For a
program that is one straight line of statements every `bound` is `exact`. `upper` is an upper bound.
`frame_sum` is a sum over frames times the calls and trips that run them, and is not a bound.

`first` describes the first item of `first_line`:

| Key | Meaning |
|---|---|
| `line`, `unit`, `statement`, `callee` | the statement: its line, the gadget that holds it (or `program`), its text without the time stamp (at most 240 bytes), and the gadget it calls |
| `register`, `address`, `bits` | the first offending cells, in the operand syntax `reg[lo:hi]`. For `gate_without_route`: the gate's operands and `qubits` |
| `operand` | the statement's own clause that names the cells |
| `via` | for cells counted at program scope that belong to a statement inside a gadget: the program statement they came through |
| `port` | for cells of a call or loop: the whole range it exports |
| `inside` | another statement the cells come from, when the VM keeps it |

### How each count is made

- **`gate_without_route`.** A route is live from its start until a later route names one of its qubits, one of
  them is allocated or released, or a call or loop uses one. A gate is counted unless one live route, complete when the
  gate starts, holds every operand. The compiler's own check (`Sysc_check.syscalls`) exempts the gates of a
  round helper, which the VM cannot recognise, so those gates are counted here.
- **`read_unwritten`, `read_before_decode`.** The cells of a read that no earlier producer of its frame covers
  leave the frame as a *need*, which the enclosing frame compares with its own producers. The count is what is left
  at program scope, and `registers` splits it by register. A producer under a guard or in a case arm counts as run,
  and a producer whose cells were merged into one range counts for the whole range.
- **`syndrome_never_decoded`** follows a write of the syndrome register in the same way until a decode reads its cells. A
  cell that is written, decoded and written again is counted. `syndrome_bits_written` and `syndrome_bits_decoded` are
  independent totals per execution; they agree for a listing that decodes every syndrome bit once.
- **`record_overwrite`** counts bits that two statements of one frame both write, and bits that a loop writes again on
  a later trip. Writes with different address shapes are not compared.
- **`record_rewritten_before_read`** counts the reads that the rule of record order refuses. `pairs_not_compared` counts
  the pairs of a read and a group of writes that could not be told apart or together; above 0 the count may miss reads.
- **`untracked_ports`** counts needs that were dropped because they could not be moved or compared. Above 0 the
  two read counts may miss reads.

`FORMALRV_VM_FINDINGS_TRACE=1` prints the needs left at program scope, the lines of the findings and the pairs not
compared on stderr.

## Conditional and paper runs

`--bounds-only` skips the allocation admission. Its status is `RESOURCE_BOUND` with `full_resource_validation: false`.

`python3 -m ftq_vm run-symbolic PATH` builds and runs the same program and adds the SHA-256 of the listing, the
executable and the inputs, hashed before and after the run. With `--paper-profile PROFILE --qec FILE.qec
--compilation-receipt RECEIPT.json` it first compares the code, the workload and the build receipt with the paper's
profile and answers `PAPER_INPUT_MISMATCH` when they differ. These are necessary conditions on the input, not a proof
that the `.qec` program is correct.

## Tests

`dune runtest --root ftq_vm/ocaml` builds the VM and runs `test/vm_verdicts`, which compares fields of the VM's
verdict on each listing with the expected ones:

- `test/expected.tsv`: one row per run of a listing of `test/fixtures`.
- `test/cases/<subject>.cases`: listings, written in the file or taken from the repository, and cases, each a listing
  with line changes and the expected fields. The format is described at the top of `test/vm_verdicts.ml`. A `note`
  marks a case that the [comparison VM](TEXT_SYSPROG.md) judges differently.

`vm_verdicts ... --actual` prints the fields each case has now, for a change that is meant to move verdicts.

`test/vm_equiv BASE CAND [--corpus ROOT] [LISTING ...]` gates a change that is not meant to move one. It runs two builds
of the VM on the same listings in five configurations and requires the same exit code and the same verdict, field by
field, apart from `cpu_seconds`, `source` and the work counters. `--ignore FIELD` names a field that is meant to differ.
