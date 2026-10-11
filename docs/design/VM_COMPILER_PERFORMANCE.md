# Resource VM and staged compiler: performance changes and how they are checked

2026-10-09. Rule for every change here: **no verdict and no listing may change.** A change is
accepted only when the equivalence checks pass against a binary built from the tree before it, and
the paper listings give the same verdict (or the same listing bytes).

The checks (2026-10-11): for the VM, `ftq_vm/ocaml/test/vm_equiv` (OCaml; `vm_equiv BASE CAND
--corpus .` runs both binaries on every listing of the repository under five configurations and
compares exit codes and verdicts field by field; `vm_equiv BASE CAND LISTING --args "--inputs F"
--max-mb 100000 --configs default` does the same for one paper listing); it replaced the
`vm-corpus` mode of `scripts/checks/check_perf_equivalence.py` after both gave the same totals on
the same 644 listings (3,220 pairs). That script still holds `vm-random` (the generated cases of
`ftq_vm/differential`) and `compiler-corpus` until they are ported.

## Changes

| Where | Change | Why it gives the same answers |
|---|---|---|
| VM, compiler | Default minor heap 8M words (64 MiB) instead of 256K, unless `OCAMLRUNPARAM` is set (`resource_vm.ml`, `Compile_profile.gc_defaults`) | The collector only decides when memory is reclaimed. |
| VM | `record_liveness` (classical-memory liveness) sorts each group's accesses once and merges per piece; open values are updated lazily through read counts and running width sums | Proof sketch in the comment above `record_liveness`. The former code (`record_liveness_ref`, in 03d0b452) was run beside it on every frame of the corpus, then deleted on 2026-10-10 (owner decision: no second implementation). |
| VM | `List.map`, `mapi`, `concat`, `(@)` by tail recursion modulo cons (OCaml ≥ 4.14) | Same lists, the function applied left to right, constant stack; checked against the stdlib on 3M-element lists under a 100K-word stack. |
| VM | `cm_loop`: import hulls computed once; a sum stops at its cap | Every term is non-negative, so a partial sum at its cap is the final minimum. |
| VM | `check_frame.cover`: the readiness test reads the first search's hits instead of searching `live` again | Between the two searches only ready-at-0 borrowed entries are added or coalesced; hits are sorted by sequence number. |
| VM | Diagnostic probe counts kept only with `FORMALRV_VM_DIAG` or `FORMALRV_VM_PROGRESS` | They are written only by those diagnostics. |

## Verification (2026-10-09, binaries built from `89ec0404` with and without the changes)

| Check | Result |
|---|---|
| `vm-corpus`: 594 programs × 5 configurations, liveness cross-check on | 2,970 identical |
| `vm-random`: `ftq_vm/differential` generators, 3 forms × runner configurations | 10,512 runs on the final binary (two seeds), 5,436 on its predecessor: 0 differences |
| `compiler-corpus`: 62 examples × 3 option profiles | 186 identical (65 compiled, 121 refused) |
| Gidney2025 q2M listing (`Counterfactual_q2M`), VM | Same verdict digest as before: 4,939,112,097,804,232 ns, 1,602,223 qubits |
| GE2021 installed listing (`c43296e0`), VM (the build before the diagnostics were removed) | Same verdict: 1,408,696,391,683,647 ns, 16,096,437 qubits |
| GE2021 compile (installed options) | Listing byte-identical (`d3965119`) |

## Measured effect (shared machine, i9-13900F; CPU seconds, both binaries run side by side)

| Run | Before | After |
|---|---|---|
| Collector setting alone, Gidney2025 fan7 VM | 714 | 342 |
| Collector setting alone, GE2021 compile | 386 s wall | 211 s wall |
| Gidney2025 q2M VM, same collector setting | 732 | 434 (1.69×) |
| GE2021 VM, same collector setting | 2,899 | 2,771 (1.05×) |

GE2021 does not use the classical-memory model, where most VM savings were; its time is in
`check_frame` (below).

## 2026-10-10: the frame checker's index and what calls it (branch `vm-perf-20261010`)

Sixteen commits on `11847189`, one per change, each gated on its own (base = the binary of the
commit before, candidate = the commit): `vm-corpus` 2,970 cases identical, `vm-random --count 150
--seed 20261010` 5,436 runs identical, and the VM unit tests (`test_bounded_table_inputs`,
`test_ocaml_composition`, `test_preparation_frames`, `test_ocaml_symbolic`: 36 tests) pass, for
every commit. First base against last candidate: the same two checks, and `vm-random --count 300
--seed 7` (10,836 runs), identical.

| Commit | Change | Why it gives the same answers |
|---|---|---|
| `434e4e84` | `repeat_reads` no longer searches, per read port, for the writes that might cover it on a later trip; `repeat_ports` computes each window's shape, stride and hull once instead of once per pair | The search's result was ignored (`external_trips = count` since the review of fix A) and nothing in it can raise; the three values are pure functions of one window. |
| `2847da50` | `combine` builds the terms in a list sorted by symbol instead of a hash table per call | Same list (nonzero coefficients, distinct symbols in order), `limited_z` on the same sums in the same order; 3,000,000 random inputs beside the former function, refusals included. |
| `f0a4572a`, `255e1a85`, `d8feb6fa`, `6f7a810c`, `8c84badc` | `Starts`: the index's ordered tables (a size class's entries by start, an owner's entries by measure, owners by least issue, busy reservations by end) are an AVL tree changed in place, with a range fold that allocates nothing, instead of Stdlib Maps scanned with `Map.to_seq_from` | Stdlib Map's balance rule and the same key order; each tree is held by one field, which keeps the returned root, and no search changes an index while it walks one. Random update sequences beside Stdlib Map: same bindings, folds, range scans (2 million) and minimum after every step. |
| `74de6ca6`, `d28e4f6d` | An index search returns hits already in sequence order without sorting them, and one group's hits without copying them | A list whose sequence numbers never increase is its own stable sort; the concatenation of one list is that list. |
| `db38119c`, `4a83a0ec` | Searches walk a register's groups directly; an entry holds its group (no lookup by hashed key on removal and expiry); a class update that moves nothing keeps the class list | The same groups in the same order (groups are never removed); the group held is the one the lookup found; the list kept is the list that was rebuilt. |
| `ae518bb9` | A release gives `remove_exact` the live entries it has just found | Nothing changes the live index between the two searches. |
| `d757c685` | `merge_sites` compares register, shape, start without building pairs | `compare` on a pair is that comparison. |
| `a8b8b990` | `window_sites` keeps piece windows in arrays and hashes each use's group once | Same minima and maxima; `Hashtbl.add` for a new group puts it where `Hashtbl.replace` did. 200,000 random use lists beside the former function. |
| `52825605` | Operand text is cut into operands, register and endpoint texts once per text | The cuts depend only on the text (and on whether the list holds records); only successful cuts are kept, and they happen at the same point of `parse_sites`, which still evaluates every endpoint, width, bound and duplicate-operand obligation at every call. |
| `b9107313` | `Symsum.eval` multiplies atoms as integers and sums integer-coefficient terms as integers | Every atom is an integer; exact arithmetic gives the same rational in normal form; atoms are evaluated in the same order. 300,000 random polynomials beside the former function, refusals included. |

Paper listings, final binary (`b9107313`) against the recorded verdicts, every field except
`cpu_seconds`, `source` and the work counters:

| Listing | Verdict | Before | After |
|---|---|---|---|
| GE2021 (`GE2021.sysprog`, `RuntimeGap/execution.inputs`) | Identical: `RESOURCE_VALIDATED`, 16,096,437 qubits, 1,408,696,391,683,647 ns | 2,275 cpu-s, 2,297 s wall, 8,911 MB (the recorded run) | 1,603 cpu-s, 1,640 s wall, 8,764 MB |
| Gidney2025 `PaperMachine_q1M` | Identical: `RESOURCE_VALIDATED`, 994,486 qubits, 1,629,848,364,870,939 ns | 245 cpu-s (the recorded run; wall and peak not recorded) | 184 cpu-s, 191 s wall, 6,011 MB |

What these figures do and do not show. "Before" is the run that recorded each verdict earlier the
same day, not a run beside the new binary: the one base run made here carried the profiler and
shared the machine with the gates (3,217 cpu-s), and the side-by-side base runs were given up when
another session needed the memory. CPU seconds on this machine move with its load (the same binary
on the same sample took 33 to 45 s unpinned). An intermediate binary (`a8b8b990`, the first eleven
commits) measured 1,554 cpu-s and 1,579 s wall on GE2021; the final one's 1,603 and 1,640 were
measured under more load, so the full listing does not show what the last five commits add. On a
fixed sample pinned to the performance cores (trips 1500 to 1529 of GE2021's IQFT loop, same
verdict from both binaries) the base took 36.0 s, `255e1a85` 28.8 s, `a8b8b990` 29.2 s, `52825605`
27.8 s and the final binary 28.4 s (best runs; a run-to-run spread of about 2 s, so the commits
after `255e1a85` are not separated from one another on it); that sample spends 27% of its time
evaluating expressions, against 8% for the whole listing. GE2021's VM audit is about 26 to 27
minutes, not yet the 20 aimed at.

## How to profile

* VM: `FORMALRV_VM_MEMPROF=FILE[:RATE]` writes an allocation profile by call stack (`Gc.Memprof`);
  with `FORMALRV_VM_MEMPROF_TIME=1` each sample is weighted by the CPU time since the previous one
  (a CPU profile sampled at allocation points; on Windows the clock moves in 15.6 ms ticks, so
  RATE 1e-4 is a good start). `FORMALRV_VM_DIAG=FILE` gives inclusive CPU per walked gadget.
* Compiler: `SYSC_PROFILE=1` (phase and per-gadget times); `SYSC_P6_ONLY=UNIT` with
  `SYSC_P6_ONLY_OUT=FILE` schedules one unit and its callees and writes its body, a byte-level
  check for a scheduler change.

## Where the time is now (open)

* **VM `check_frame`: about half of GE2021** (53.9% in a profile taken after the first eight
  commits of 2026-10-10; the final binary was profiled only on the sample), with no single cost
  left in it: per borrowed operand two index searches (live, busy), a busy reservation and its
  expiry, and at the end of a frame the use windows. What would move it is not in these functions:
  - `synthRotpZZ` is walked 139,680 times and `synthItemZZ6` 87,269 times in GE2021 (35,600 frame
    checks of about 150 actions in a 30-trip sample): their parametric summaries are keyed by the
    trip's bounds, so every trip of the IQFT loop walks them again. Whether a coarser key is sound
    is a question for the summary cache, not a speed change.
  - Statement text (kinds, times, operands) is read again at every walk; operand cuts are now kept,
    the rest is not.
  - `seval`'s term-by-term sums (5.7% in that profile) are recomputed for the same expression and numbers; keeping
    them would change the sum-term budget's count and the order of fresh `sum#` symbols.
  - The events of a frame are sorted with a comparison that is not a total preorder (owner 0
    compares equal to every owner), so the order depends on the merge sort's own steps: it was
    left as it is.
* **Compiler, Gidney2025 (about 64 min):** the listing checker `L2 demand` (930 s: `gLoop1` 656 s,
  `tailAfterPrimes` 272 s), `L2b` round blocks (`powerProductRelease` 370 s), `P3 maintenance
  contract` (300–445 s), and, with `local-rounds`, a whole second compile.
  `--opt …,local-rounds,keep-routes=surfaceRound__Surface` skips the first compile (64 → 47 min) and
  its listing has the same VM verdict on every field, but it is not byte-identical: fresh binder
  names (`rv_trip46` against `rv_trip19`) come from counters that the discarded first run advanced,
  and sums order their terms by those names. Resetting the counters per run would make the output
  independent of discarded work (and change recorded listings by renaming only).
* **Cain–Xu M6:** the VM refuses `NONUNIFORM_LOOP` (`loop#3116%2=0`) after about 4 h: a missing
  loop shape, not a resource figure.
