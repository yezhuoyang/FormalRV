# VM: summary caches that change no verdict, and how a run ends

[Documentation guide](../README.md) · [Code map](../codemap/README.md)

Status: installed in `ftq_vm/ocaml/resource_vm.ml` on the owner's approval (8 November 2026: adopt as an edit of the VM of record, unconditional, local limits in the direct mode, exit codes 3 and 4 with their consumers updated, the SIGINT gap accepted). It invalidates every stored verdict, as every VM edit does, and every stored point is rerun. Prototypes and eight rounds of independent review preceded it (the spill tier from proto4; the statuses, exit codes and limits from proto5 to proto8).

## What it is for

The VM keeps summaries of walked calls in memo tables. Before this edit a table that grew above `FORMALRV_VM_CACHE_LIMIT` dropped its old generation, and a dropped entry was walked again when it was next needed. Walking again is sound, but a walk again is not the same execution: it spends the sum term budget again, counts nodes against `FORMALRV_VM_STRUCTURE_LIMIT` again, checks contracts again (so `instances` moved with the cache size), and can reach a learned table in another state. So the verdict, its counts, and whether a limit was reached depended on how much memory the run was given. Zhou2025's paper point needed more than 18 GB at the default tables; with a smaller bound it gave other counts.

Now no entry is ever walked again. An entry that leaves RAM is written to a spill file and read back when it is next needed. The walk under every memory bound is the walk of the unbounded memo: every count, budget, serial and learned table advances identically, and the verdict and its work counters are the same.

## The spill file

- **What leaves RAM.** A generation of the summaries, parametric and arm tables when the current one reaches `FORMALRV_VM_CACHE_LIMIT` entries (default 4000) or, with `FORMALRV_VM_CACHE_WORDS=N`, about N/2 estimated words. A case join when the case memo holds 24 joins, or `FORMALRV_VM_CACHE_LIMIT` when that is set. With `FORMALRV_VM_CACHE_SCOPE=1`, the entries an outermost single-trip region of a step loop adds leave RAM at its end; with `=2`, the parametric ones too.
- **Where it goes.** An entry is appended once to a spill file in `FORMALRV_VM_SPILL_DIR`, else in a fresh directory under the temporary directory. The file is opened when the run starts, in every setting, so an unusable directory fails the same way under every bound. File and directory go at exit, on a signal too.
- **How it comes back.** A RAM index per table maps the digest of the key, marshalled without sharing (equal keys give equal bytes), to where key and entry lie. A lookup that misses in RAM reads the entry back, and the caller counts a hit, as for any other.
- **Checks on every read.** Key and entry are checked against their digests before the entry is unmarshalled. A damaged or unreadable one ends the run where it is met, as VM_FAILURE SPILL_IO, so no handler of the walk can take it for a miss or a refusal.
- **Identity.** `pf_none` (the empty protocol-findings ports) is told by identity. A summary whose `ports.pf` was `pf_none` itself has it again after a read. No other comparison by identity reaches a memo entry (the audit is in the review record).
- **What nothing does.** No entry is changed after it is put in a table (every array the VM writes is a fresh copy). No entry holds a closure, a lazy value or a table.
- **`FORMALRV_VM_SPILL_CHECK=1`.** On top of the digests, an entry read back must marshal again to its own bytes, and the spilled entry, while it is alive, must still be what was spilled. At the end, every spilled entry still alive or collected is compared. A difference exits 87.
- **`FORMALRV_VM_CACHE_STATS=1`.** The entries spilled and read back, with their bytes, on stderr.

The other caches are never evicted (the templates, the learned tables of parametric and wide walks, `sum_memo`, the formal caches), or they are evicted by their own size or by the walk itself (`expression_cache`, the operand caches, `relational_memo`, `shape_memo`). In the second group the point of eviction is the same in every setting, because the walk is.

The summaries key also holds whether the walk is speculative (parametric or whole-range), as the arm memo's key already did, because the contract step checks and measures otherwise there.

## How a run ends

| Exit | Status | When |
|---|---|---|
| 0 | a verdict | `RESOURCE_VALIDATED`, `RESOURCE_BOUND`, ...; `work_limits_recovered` lists the local limits a fallback recovered from, when there are any |
| 2 | `ERROR` | a refusal; `work_limits_raised` lists the local limits raised before it, when there are any |
| 3 | `INCONCLUSIVE` | a work limit ended the run: the refusal's fields (contracts measured so far, provenance, violations), the limit's `code`, the run's own refusal in `refusal_after_limit` or `refusal_code` |
| 4 | `VM_FAILURE` | not a verdict: `SPILL_IO`, `TEMP_IO` (the reactive pass's output file), `VM_IO` (a diagnostic file), `REACTIVE_PASS`, `UNCAUGHT_EXCEPTION` (also while the run's end is printed) |
| 87 | none printed | the spill check found a difference |
| 128 + n | none printed | signal n: SIGHUP, SIGINT, SIGTERM |

The work limits are of two kinds.

- **Global.** `STRUCTURE_LIMIT` and `TIME_LIMIT` end the run INCONCLUSIVE whatever a caller made of them. They are noted where they are passed. A refusal raised after one is kept in `refusal_after_limit`. Only the VM's refusals and limits become INCONCLUSIVE after a limit: any other exception (a crash, a file that fails) is still VM_FAILURE, so a crash is never stored as a non-verdict. A global limit passed in the main pass ends the run before a reactive second pass starts.
- **Local.** `SUM_TERMS_LIMIT` (the sum term budget; the refusal keeps its record code NONUNIFORM_LOOP, shown as `refusal_code`), `PARTITION_LIMIT` and `RECURSION_LIMIT` are raised as before, the same exception, code and message, so a fallback that recovers from one goes on as before. The exception is kept. The run is INCONCLUSIVE only when its final refusal is physically that exception, reaching the top as raised. A refusal that a caller builds from it, or any other refusal, stays the record's ERROR with exit 2 and lists `work_limits_raised`: a real refusal stays visible. A verdict reached after recovering from one lists it in `work_limits_recovered`; in text mode, one line says so.

The reactive second pass follows the same rules. Its object is taken only when it is the second pass's own:

- COMPUTED or REFUSED (any refusal of its walk) with exit 0;
- INCONCLUSIVE with exit 3;
- with exit 2, only ERROR NONUNIFORM_LOOP (a loop partition the pass could not localize, its `Split_loop` and `Residue_split` ends).

A second pass stopped by a signal (exit 128 + n) stops the run with the same exit and no object, as a signal to the run does. Anything else ends the run as VM_FAILURE REACTIVE_PASS: an IO end, a VM failure, an exception, or no object. A COMPUTED object lists the local limits the pass recovered from. The pass's output file goes on every path. The pass's stderr reaches the run's stderr; the VM before this edit sent it to `/dev/null`.

The VM's diagnostic files (`FORMALRV_VM_DIAG`, `FORMALRV_VM_MEASURE`, `FORMALRV_VM_MEMPROF`) are opened when the run starts. One that cannot be written is VM_FAILURE VM_IO before any work, so stdout carries exactly one status object. A failure at exit, after the verdict line, is said on stderr only.

## Knobs

| Variable | Meaning |
|---|---|
| `FORMALRV_VM_CACHE_LIMIT=N` | entries per generation in RAM (default 4000); with it set, the case memo keeps N joins |
| `FORMALRV_VM_CACHE_WORDS=N` | a generation also changes at about N/2 estimated words |
| `FORMALRV_VM_CACHE_SCOPE=1\|2` | region scope: a single-trip step-loop region's entries leave RAM at its end (2: parametric ones too) |
| `FORMALRV_VM_SPILL_DIR=D` | the spill file's directory (default: a fresh one under the temporary directory) |
| `FORMALRV_VM_SPILL_CHECK=1` | every read checked beyond the digests; exit 87 on a difference |
| `FORMALRV_VM_CACHE_STATS=1` | spill counts on stderr |
| `FORMALRV_VM_TEST_SPILL_CORRUPT=key\|value` | test: one bit of what is written is flipped |
| `FORMALRV_VM_TEST_CHILD_FAIL=io` | test: the reactive second pass cannot read its input |

`provenance.environment` lists the variables the VM reads that are set, as `NAME=VALUE`; a value that holds a path (a `/`, a `\`, or a drive prefix such as `C:`) is shown as `set`, so no absolute path reaches a stored verdict.

- `memory` holds the memory bounds and the run's memory parameters, which change no verdict by construction: the cache knobs above, `TMPDIR`, `OCAMLRUNPARAM` and `CAMLRUNPARAM`.
- `other` holds the rest.

`point_folder verify --rerun` gives the VM the variables of `other` that the stored verdict records, at their recorded values, and compares that list; it gives none of `memory` and compares verdicts without it.

## Claims

1. Under every memory bound the run is one execution: the same verdict, the same counts, the same work counters, the same limits reached. A memory bound changes only RAM, disk and time.
2. Every limit but TIME_LIMIT counts work of the walk, which is the same under every bound. TIME_LIMIT is a CPU budget, the one limit that can fall differently from one run to another.
3. A VM_FAILURE is never a verdict. Two memory settings can turn a run into one: a disk that fills up mid-run (a smaller bound spills more), and a stack too small for the walk (`OCAMLRUNPARAM=l=8k` turns `r2_recursion_evict` into VM_FAILURE UNCAUGHT_EXCEPTION "Stack overflow"). Both are setting-dependent, and both end as VM_FAILURE, never as a verdict or a refusal.
4. INCONCLUSIVE is never a verdict and never a refusal. A real refusal is not hidden behind a local limit.

## What changes on rerun

- Runs whose memo never dropped an entry give the same JSON as before. The only addition is `provenance.environment` under `--provenance` or `--require-specs`.
- Runs whose memo dropped entries before (Pinnacle r6 at the default limit; Zhou2025's K70 piece at limit 40) now report the unbounded memo's counts. `instances` and `symbolic_instances` are lower where the old VM checked a dropped call again: Pinnacle by 18 instances on four gadgets; K70 7,106 → 2,771 on 45 gadgets. `summary_nodes_visited` is lower too.
- A run that reached STRUCTURE_LIMIT, TIME_LIMIT, or a local limit's own refusal now says INCONCLUSIVE with exit 3, not ERROR with exit 2.
- A listing whose speculative and exact walks of one key differ now gets the exact walk's checks (the speculative flag in the key). The reviews' footprint demonstrations then refuse RECORD_NOT_READY where the old VM validated them from the speculative entry.
- A run whose reactive second pass is stopped by a signal (^C to the process group) stops with the signal's exit, where the old VM printed a verdict with the field NOT_COMPUTED. The second pass's stderr is no longer discarded: with `FORMALRV_VM_CACHE_STATS=1` such a run prints two `resource_vm cache:` lines.

## Consumers

- `ftq_vm/ocaml/points/machine_point.ml`: `INCONCLUSIVE <code>` is a stored non-verdict like `ERROR <code>`, recorded in the index of the points the same way; a refusal met after a local limit was raised is indexed `ERROR <code> after <first limit's code>` (no stored point carries `work_limits_raised` yet, so no index string changes); `VM_FAILURE` is never stored; reruns are compared without `provenance.environment`.
- `ftq_vm/ocaml/test/vm_verdicts.ml`: exit code 2 for ERROR, 3 for INCONCLUSIVE, 4 for VM_FAILURE, otherwise 0; the `--actual` line of an INCONCLUSIVE run is written like an ERROR's.
- `vm_equiv`, `tail_loops` and `wires_differ` compare statuses and exit codes between two runs and need no change.

## Tests

`ftq_vm/ocaml/test/neutral_cache.ml` (dune test) runs the listings of `test/neutral_cache/`, written by the reviews of the design, under eight memory bounds:

- unbounded, default, cache limits 1 and 2, one word, region scope 1 and 2, and cache limit 1 with the spill check;
- the whole verdicts and exit codes must agree, work counters included;
- fields named per case pin the statuses above.

Every run is given `FORMALRV_VM_CACHE_STATS=1`, and a case names the settings in which some process of the run must read entries back from the spill file, so the test fails when the spill stops being exercised: the summaries, parametric and arm memos (`spill_all`, `r1_gate_regress`, `r2_recursion_evict`), the case-join memo at the default setting too (`cj2_case_join_readback`, 24 joins read back), the region scope (`a2_footprint`) and the reactive second pass (`c3_reactive_readback`).

Its failure runs must end in a VM failure or exit 87, never a verdict: a damaged spill file, an unusable temporary or diagnostic directory, a reactive pass that cannot read its input.

## Open

- SIGINT while the reactive second pass runs: sent to the process group (^C at a terminal), the second pass stops with 130 and the run with it, exit 130, no object. Sent to the run alone, it is lost: `Sys.command` ignores it in the caller, and the run goes on to its verdict. SIGTERM and SIGHUP to the run alone end it with 143 and 129 once the second pass ends. The VM links no `unix` (owner: accepted).
- No listing yet reaches PARTITION_LIMIT. An exact partition cuts a loop of n trips into at most 2n − 1 regions, below the limit, so only residue-class walks that are given up can pass it.
- The spill file is never compacted. Zhou2025's paper point writes about 70 MB a window.
- `provenance.environment` is left out of the rerun comparison and inspected nowhere else: a stored verdict made under semantic knobs passes the checks (CainXu2026's `reproduce.sh` sets `FORMALRV_VM_ACTUAL_SERVICES` and `FORMALRV_VM_STRUCTURE_LIMIT`). A later check could flag semantic knobs in stored verdicts.
- Templates are keyed by the gadget's name only and keep their first measurement, speculative or not (older than this edit), so a speculative measurement can reach an exact call through a template. The speculative bit of the summaries key does not cover that path.
