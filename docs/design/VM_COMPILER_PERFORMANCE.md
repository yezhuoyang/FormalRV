# Speed of the resource VM and of the staged compiler

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) ·
[Compiler](../../compiler/README.md)

A paper program compiles to a listing with up to several million lines, and one VM run walks all of it. This
page describes the data structures that keep both programs fast, how a speed change is checked, how to audit
a piece of a listing, and how to profile. No speed change may change a verdict or a listing.

## Checking a speed change

Build the program before the change (`BASE`) and after it (`CAND`), then compare them on the same inputs.

| Program | Command | What must be equal |
|---|---|---|
| VM | `dune exec --root ftq_vm/ocaml ./test/vm_equiv.exe -- BASE CAND --corpus .` | exit codes and all verdict fields, on every listing of the repository up to 3 MiB in six configurations |
| VM, one large listing | the same with `LISTING --args "--inputs FILE" --max-mb N --configs default` | the same |
| VM, generated programs | `python3 scripts/checks/check_perf_equivalence.py vm-random BASE CAND` | the same, on the programs of [`ftq_vm/differential`](VM_DIFFERENTIAL_CAMPAIGN.md) |
| Compiler | `python3 scripts/checks/check_perf_equivalence.py compiler-corpus BASE CAND` | exit code, listing (byte by byte), checker report and refusal, for the examples under three option profiles |

CPU time, the source path and the work counters (`summary_nodes_visited`, `cached_gadget_instances`,
`summary_cache_hits`) are not results. They are left out of the comparison. `vm_equiv` reports changed work
counters apart.

## The resource VM

The VM spends most of its time in the frame check, which decides for every operand whether its qubits are
allocated and free (`check_frame` in `ftq_vm/ocaml/resource_vm.ml`).

- **Index of live and busy qubits.** Sites are grouped by register and symbolic shape. Within a group two
  sites differ by a constant, so overlap is an interval query on a balanced tree ordered by start
  (`Starts`). Other groups are first excluded by a bound on the difference of the shapes, then compared
  exactly. Entries that have expired leave the index.
- **Text and expressions.** Operand text is cut into its parts once per text. Widths, bounds and duplicate
  operands are still checked at every walk.
- **Obligations.** The conditions that a walk with parameters records are merged into intervals as they
  arise, so their number does not grow with the number of pairs of sites.
- **Classical memory.** `record_liveness` sorts the accesses once and is linear in their number. The
  argument is in the comment above it.
- **Garbage collector.** The minor heap has 8M words (64 MiB) unless `OCAMLRUNPARAM` is set. This changes
  only when memory is reclaimed.

How summaries are reused is described in [How the resource VM repeats a
summary](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md), and how they are kept in bounded memory in
[VM_NEUTRAL_CACHE.md](VM_NEUTRAL_CACHE.md).

### Large `case` gadgets

Some gadgets are one `case` with an arm for each logical qubit of a block, over a thousand arms for the code
of CainXu2026. Three rules avoid repeated work on them:

| Rule | What it keeps | Switched off by |
|---|---|---|
| Arm memo | The summary of an arm that has no loop, guard, `case` or call, under its line, the values of the names it mentions, the frame depth and the modes of the walk. It is kept only if no value names a loop index | `FORMALRV_VM_NO_ARM_MEMO=1` |
| Join of the arms | A window that several arms repeat is held once. The joined summary is kept under the list of the arms' keys | `FORMALRV_VM_NO_CASE_JOIN=1` |
| Loop names | A loop index is named by the loop's line, frame depth and bounds, so summaries that mention it are found again when the enclosing gadget is walked again | `FORMALRV_VM_FRESH_LOOPS=1` |

With `FORMALRV_VM_ARM_MEMO_CHECK=1` the VM walks every reused arm again, recomputes every kept join, and
compares. A difference is printed and ends the process with exit code 86. It is not reported as a refusal,
because the fallback of an enclosing walk could take a refusal and continue.

The arm memo and the join return what a new walk would compute. Loop names can also change which of two
sound walks is used at a later call (with parameters or exact), so their effect is checked by comparing
verdicts with and without the switch.

## The staged compiler

- **Conflicts in a loop body.** Pipelining needs to know which pairs of statements touch a common qubit or
  record. `conflict_matrix` in `compiler/lib/qec_to_sys/schedule/conflicts.ml` answers this for all pairs
  together: accesses with the same symbolic part are swept as intervals, and the prover is asked only about
  distinct pairs of spans that are still undecided.
- **Fewer prover calls.** If the difference of two addresses has only positive coefficients, a proof that
  they are apart stays valid when the constant grows (`Address_separation.rising`). One threshold, found by bisection,
  then settles all larger constants. The argument is written above the function.
- **Late placement.** `Late_index` finds the earliest later statement that conflicts with a given one
  without scanning all of them.
- **Shared expressions.** Index expressions are shared graphs. Substitution and folding visit a shared node
  once and return an unchanged node as it is (`Gexpr.fold_shared`).
- **Parallel template checks.** `Work_pool` runs them on up to four domains; `FORMALRV_JOBS=N` sets the
  number.
- **Memory.** The minor heap is set as in the VM. `FORMALRV_HEAP_BUDGET_MB=N` forces a full collection when
  the heap may have passed `N` MB. It changes the memory used, not the output.

Every pass starts from the counters and tables of a new process, so a listing does not depend on what was
compiled before it. The tests are `fold_shared.ml`, `heap_budget.ml`, `pass_state.ml` and `work_pool.ml` in
`compiler/test`.

## Auditing a piece of a listing

A change or a suspicion can often be judged on one part of a program. The VM walks a part alone with these
options:

| Option | What is walked |
|---|---|
| `--statement K` | the K-th top-level statement of the program, as written |
| `--statement K --inner J` | the J-th statement of the gadget that this statement calls |
| `--statement K --inner J --trips LO:HI` | trips `LO` to `HI - 1` of that statement, if it is a loop |
| `--root "G(a, b)"` | one call of the gadget `G` with these arguments, or `--root @FILE` to read the call from a file |

The verdict names the piece (`program_statement`, `program_inner`, `program_trips`, `program_root`). It is
not a verdict of the listing, and `--require-specs` refuses these options. The pieces together do not check
what the statements do side by side: storage handed from one to another, records one writes and another
reads, and total capacity. `--root` does not check that the program makes the given call. Tests:
`statement_option.cases` and `inner_option.cases` in `ftq_vm/ocaml/test/cases`.

## Profiling

| Variable | Effect |
|---|---|
| `FORMALRV_VM_DIAG=FILE` | CPU time for each walked gadget, and why loops were cut |
| `FORMALRV_VM_PROGRESS_EVERY=S` | a progress line on stderr every S CPU seconds |
| `FORMALRV_VM_MEMPROF=FILE[:RATE]` | an allocation profile by call stack |
| `FORMALRV_VM_MEMPROF_TIME=1` | with it, samples weighted by CPU time |
| `FORMALRV_VM_MEMPROF_LIVE=1` | with it, also the samples still reachable at exit: what holds the heap |
| `FORMALRV_VM_TIME_LIMIT=S` | stop after S CPU seconds |
| `SYSC_PROFILE=1` | compiler: time for each stage and gadget, and heap size at the end of the last collection cycle |
| `SYSC_P6_ONLY=UNIT`, `SYSC_P6_ONLY_OUT=FILE` | compiler: schedule one gadget and those it calls, and write its body |

## A measured run

[VM_COMPILER_BENCHMARK_2026_10_13.json](VM_COMPILER_BENCHMARK_2026_10_13.json) records one run of the
textbook Shor program (`FormalRV/Audit/Textbook`) at RSA-2048 on a desktop with 32 GB of memory. Compilation
took about 12 minutes and the VM about 4.5 minutes. The file holds the commands, options, hashes and the
verdict. It belongs to an earlier build of both programs, as its hashes show.

## Limits

- The equality checks are tests. They show equal answers on the inputs that were run.
- A gadget that is walked for many different arguments costs time for each of them. A loop that calls
  two-wire gadgets at every pair of positions, as in an inverse Fourier transform, is fast only if the
  listing prints the inner loop by distance (compiler option `distance-loops`).
