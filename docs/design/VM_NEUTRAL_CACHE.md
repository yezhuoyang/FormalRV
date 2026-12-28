# VM: memory bounds that change no verdict, and how a run ends

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Code map](../codemap/README.md)

The resource VM keeps the summary of every walked call in memo tables. A paper listing has millions of distinct
calls, so the tables need a bound on memory. This document says how the bound works without any effect on the
verdict, and how the end of a run separates a refusal, a work limit and a failure of the VM.

## The rule

No memo entry is ever walked again. An entry that leaves memory is written to a spill file, and is read back
when it is next needed. Walking a call again would be sound, but it would be another execution: it would spend
the budgets again, count contract instances again, and might be cut into other regions, because the VM has
learned more in between. With the spill file, the walk under every memory bound is the walk with unbounded
tables, so the verdict, the counts, the work counters and the limits that are reached are the same.

The tables that spill are those of the summaries, the parametric walks, the arms of a `case` and the joins of
its arms. The other caches either are never evicted or are evicted by a rule that does not depend on the
memory settings.

### The spill file

- A table has two generations. When the current one is full it becomes the old one, and the entries of the
  previous old one go to the file. An entry found in the old generation moves back to the current one.
- Every entry is written once. An index in memory maps the digest of its key to its place in the file.
- Key and entry are checked against their digests before the entry is used. A damaged or unreadable entry ends
  the run at that point as `VM_FAILURE` with code `SPILL_IO`. No fallback of the walk can take it for a miss or
  a refusal.
- No entry changes after it is put in a table.
- The file is opened when the run starts, whatever the settings are, so an unusable directory fails in the same
  way under every bound. It is removed at exit, and also after a signal.

### Settings

| Variable | Meaning |
|---|---|
| `FORMALRV_VM_CACHE_LIMIT=N` | entries per generation, default 4000; when set, also the bound of the table of `case` joins, whose default is 24 |
| `FORMALRV_VM_CACHE_WORDS=N` | a generation also ends at about N/2 estimated words |
| `FORMALRV_VM_CACHE_SCOPE=1` or `2` | the entries added in an outermost single-trip region of a `step` loop leave memory at its end; with 2, the parametric ones too |
| `FORMALRV_VM_SPILL_DIR=D` | the directory of the spill file; by default a fresh one under the temporary directory |
| `FORMALRV_VM_SPILL_CHECK=1` | every entry read back is also compared with its own bytes, and with the original while that is in memory; exit 87 on a difference |
| `FORMALRV_VM_CACHE_STATS=1` | the counts of entries written and read back, on stderr |

`provenance.environment` in the verdict lists the variables the VM reads that are set. Its list `memory` holds
the settings above and those of the OCaml runtime, which change no verdict. Its list `other` holds the rest. A
value that contains a path is shown as `set`. `point_folder verify --rerun` gives the VM the recorded
variables of `other`, and compares verdicts without the list `memory`.

## How a run ends

The [VM guide](../../ftq_vm/README.md#verdicts-and-exit-codes) lists the statuses with their exit codes 0, 2, 3
and 4. Two more ends print no verdict: exit 87 is a difference found by the spill check, and exit 128 + n is
signal n (`SIGHUP`, `SIGINT`, `SIGTERM`).

### Work limits

| Code | Limit | Kind |
|---|---|---|
| `STRUCTURE_LIMIT` | distinct summary nodes; `FORMALRV_VM_STRUCTURE_LIMIT`, default 2,000,000 | global |
| `TIME_LIMIT` | CPU seconds; `FORMALRV_VM_TIME_LIMIT`, no default | global |
| `SUM_TERMS_LIMIT` | terms of symbolic sums; `FORMALRV_VM_SUM_TERMS`, default 400,000,000 | local |
| `PARTITION_LIMIT` | regions one loop is cut into; `FORMALRV_VM_PARTITION_FACTOR` | local |
| `RECURSION_LIMIT` | 256 active gadget calls | local |

A global limit ends the run as `INCONCLUSIVE`, whatever the caller makes of it. A refusal that follows it is
kept in `refusal_after_limit`.

A local limit is raised like any refusal, so an attempt that has a fallback goes on. What the run reports
depends on how it ends:

| End of the run | Report |
|---|---|
| the final refusal is the limit itself | `INCONCLUSIVE` with the code of the limit; `refusal_code` when the refusal had another code |
| another refusal | `ERROR`; the limits raised before it are in `work_limits_raised` |
| a verdict | the verdict; the limits it recovered from are in `work_limits_recovered` |

So a real refusal is never hidden behind a limit, and a limit is never reported as a refusal of the listing.

### Failures of the VM

`VM_FAILURE` is never a verdict and is never stored as one. Its codes are `SPILL_IO` (the spill file),
`TEMP_IO` (the output file of the reactive pass), `VM_IO` (a diagnostic file), `REACTIVE_PASS` and
`UNCAUGHT_EXCEPTION`. A diagnostic file that cannot be written ends the run before any work.

The second run of [rule 4](VM_REACTIVE_EXPECTED_TIME.md) follows the same statuses. Its object is taken only
when it is `COMPUTED` or `REFUSED` with exit 0, `INCONCLUSIVE` with exit 3, or an `ERROR` with code
`NONUNIFORM_LOOP` and exit 2. A signal to the second run stops the whole run with the same exit code. Any other
end is `VM_FAILURE` with code `REACTIVE_PASS`.

## Why the bound changes no verdict

- A lookup returns the same entry whether it is found in memory or in the file, and the caller counts a hit in
  both cases. The walk therefore takes the same steps under every bound.
- All limits except `TIME_LIMIT` count steps of the walk, so they are reached at the same point. `TIME_LIMIT`
  counts CPU time and can fall differently in two runs with the same settings.
- A memory setting can end a run only as `VM_FAILURE`, for example when the disk is full.

## How it is checked

`ftq_vm/ocaml/test/neutral_cache.ml`, a dune test, runs the listings of `ftq_vm/ocaml/test/neutral_cache/`
under eight settings: unbounded, default, limits 1 and 2, one word, scope 1 and 2, and limit 1 with the spill
check. The verdicts, exit codes and work counters must agree. A case names the settings in which entries must
be read back, so the test fails if the spill file is no longer used. Other cases fix the statuses above:

| Listing | Setting | Expected |
|---|---|---|
| `l1_sum_budget_refuses` | `FORMALRV_VM_SUM_TERMS=3` | `INCONCLUSIVE`, `SUM_TERMS_LIMIT`, `refusal_code` `NONUNIFORM_LOOP` |
| `l2_sum_budget_recovered` | `FORMALRV_VM_SUM_TERMS=11` | `RESOURCE_VALIDATED` with `work_limits_recovered` |
| `l4_recovered_then_refuses` | `FORMALRV_VM_SUM_TERMS=11` | `ERROR`, `REGISTER_BOUNDS`, with `work_limits_raised` |
| `l3_recursion_limit` | default | `INCONCLUSIVE`, `RECURSION_LIMIT` |
| `spill_all` | `FORMALRV_VM_TEST_SPILL_CORRUPT=value` | `VM_FAILURE`; exit 87 with the spill check |

The last kind of case damages the spill file, takes away a directory, or stops the reactive pass from reading
its input. None of these runs may end in a verdict.

## Limits

- A `SIGINT` sent only to the first process while the reactive second run is active is lost, and the run goes
  on to its verdict. A `SIGINT` at the terminal reaches both processes and stops the run.
- No test listing reaches `PARTITION_LIMIT`.
- The spill file only grows during a run.
- The table of gadget templates is keyed by the name of the gadget and keeps its first measurement, also when a
  speculative walk made it.
