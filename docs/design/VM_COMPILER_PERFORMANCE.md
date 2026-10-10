# Resource VM and staged compiler: performance changes and how they are checked

2026-10-09. Rule for every change here: **no verdict and no listing may change.** A change is
accepted only when `scripts/checks/check_perf_equivalence.py` passes against a binary built from
the tree before it, and the paper listings give the same verdict (or the same listing bytes).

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

## How to profile

* VM: `FORMALRV_VM_MEMPROF=FILE[:RATE]` writes an allocation profile by call stack (`Gc.Memprof`);
  with `FORMALRV_VM_MEMPROF_TIME=1` each sample is weighted by the CPU time since the previous one
  (a CPU profile sampled at allocation points; on Windows the clock moves in 15.6 ms ticks, so
  RATE 1e-4 is a good start). `FORMALRV_VM_DIAG=FILE` gives inclusive CPU per walked gadget.
* Compiler: `SYSC_PROFILE=1` (phase and per-gadget times); `SYSC_P6_ONLY=UNIT` with
  `SYSC_P6_ONLY_OUT=FILE` schedules one unit and its callees and writes its body, a byte-level
  check for a scheduler change.

## Where the time is now (open)

* **VM `check_frame`: 57% of Gidney2025 and most of GE2021.** Per event: `cover` (26%), the
  interval index's sequence scans (`ZMap.to_seq_from`, about 14% of CPU) and size-class updates
  (`class_update`, 9%; the class list order is not observable: searches sort by sequence number and
  `merge_sites` is canonical). An allocation-free ordered scan would remove most of the sequence cost.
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
