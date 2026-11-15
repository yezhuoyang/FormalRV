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

## 2026-10-11: each paper against the target (compile and VM audit under 30 minutes, i9-13900F, 32 GB)

| Paper | Compile, before | Compile, now | VM, before | VM, now | Sum now |
|---|---|---|---|---|---|
| GidneyEkera2021 (title machine) | 33 min, 7.5 GB (2026-10-10, two passes) | 127 s, 6.0 GB (one pass, `keep-routes`; compiler `c7c08390`, measured by formalrv-17) | 2,275 cpu-s, 38 min, 8.9 GB | 1,620 cpu-s, 27.7 min, 9.7 GB | 29.8 min |
| Gidney2025 (paper machine `PaperMachine_q1M` for the compile, current point for the VM) | about 5 min | 131 s (head compiler, 2026-10-11) | 245 cpu-s (q1M) | 242 to 261 cpu-s, 4.5 min, 8.0 GB (current point) | about 7 min |
| CainXu2026 | 3,722 s (M6) and 10,806 s (M7), both of the superseded unary-lookup program | no listing: the decoded program's staged compile was stopped by the memory guard inside the scheduler after 319 s, at a 9.8 GB working set with 2 GB free (24 units placed) | not completed: about 30 GB wanted on 2026-10-08 (M7) | no listing to walk; on the unary listing the VM now holds 4.2 GB (below) and is limited by time | none |

Every verdict in the "now" columns equals the recorded one field by field; the gates are those of the first section.

**The VM's memory on Cain–Xu (`38577cab`).** On the unary listing (5.6 million lines; three fan-ladder gadgets of 2.28, 1.61 and
1.07 million lines) the VM passed 7.2 GB after 170 s and grew by about 30 MB/s. A picture of the live heap at 120 cpu-s
(`FORMALRV_VM_MEMPROF_LIVE=1`, below): 4.4 GB, of which 66% under `check_frame.cover` → `defer_kind`, 17% the parsed listing and
15% parsed sites. `defer_kind` kept one "these two parametric sites alias only through their bases" obligation per pair of
sites and merged them into forbidden intervals when the frame ended. They are now merged as they arrive (an ordered map of
intervals per kind and per symbolic part of the difference of the two bases); the frame emits the same obligations. The heap
then stays at 4.0 to 4.25 GB (79 minutes, 105 million summary nodes, 502 gadget walks and 1,867 reuses; the run was stopped
there, the listing being superseded).

**What is left for Cain–Xu.**
- The compiler's scheduler: the heap goes from 4.6 to 10 GB over the fan ladders and the logical frames, before the program's
  own gadgets are scheduled (the Cain–Xu lane's work).
- The VM's time: in the first 600 cpu-s on the unary listing `check_frame` is 70% (its `cover` 55%), and 37% of all time is
  the sort of a search's hits by sequence number (`index_overlapping`): for a target, every live entry of a group of another
  symbolic shape of the same register is a hit when the interval of the difference of the two shapes is wide, so a `cover` costs
  the number of live entries, and each hit then passes the disjointness tests and `defer_kind`. The fan ladders are walked again
  for every call instance a summary cannot serve. The same merging that fixed the memory (one interval set per group, not one
  entry per site) is the candidate for `cover`; it has to give the same obligations and the same refusals.
- An earlier run on M6 ended in `NONUNIFORM_LOOP` (below); whether the decoded program has that loop shape is not known until
  it has a listing.

## 2026-10-12: the Cain–Xu listing in the VM: case arms, their join, loop names

The decoded-lookup program's listing (7.45 million lines, 706 MB) is 6.6 million lines of three fan-ladder gadgets, each one
`case` of 1,480 arms (LP24 is a [[5278, 1480, 24]] code: one arm per logical qubit of a block, 800 to 2,200 gates each), plus
seven logical-frame gadgets of the same shape. A `case` whose selector varies walks every arm it takes as a closed frame and
joins the arms as alternatives. Where the time went, measured on the whole one-zone listing at the paper point (run of
101 minutes on the VM with the arm memo only, stopped): fanLadderX 3,043 cpu-s in 96 walks, logicalFrameX_c 1,663 s in 96,
fanLadderZ 474 s in 82, logicalFrameZ_c 281 s in 83: 95.8% of the first 5,700 cpu-s.

| Change | What it keeps or avoids | Switch for the former behaviour |
|---|---|---|
| Arm memo (`arm_memo`) | The summary of an arm whose statements are leaves, under the arm's line, the values of the names its lines mention (numbers or parameter expressions only: never a loop symbol), the frame depth and the walk's modes. | `FORMALRV_VM_NO_ARM_MEMO=1` |
| Join of a `case` (`case_memo`, `same_windows_once`) | An entry of the joined window list equal to an earlier one is held once (in a frame's check the second is a repetition of the first: same time, line, owner). The joined summary is kept under the list of the arms' memo keys and looked up before any arm is walked. | `FORMALRV_VM_NO_CASE_JOIN=1` |
| Loop names (`loop_symbol`) | A loop's index symbol is named by the loop (line, frame depth, bounds) instead of a fresh number per walk, so a call summary keyed by an inner loop's symbol is found again by the next walk of the enclosing gadget. | `FORMALRV_VM_FRESH_LOOPS=1` |
| Refusal counting (`param_walk_once`) | A parametric walk refused on an operand that is not affine in indices of enclosing loops is not counted among the three refusals after which a gadget is walked exactly from then on. | `FORMALRV_VM_PARAM_COUNTS_LOOP_REFUSALS=1` |
| Operand overlap, route lookup | The overlap check of a long operand list by sorting; the live route of a gate operand by binary search. Same answers and refusals. | none |

**Check mode.** `FORMALRV_VM_ARM_MEMO_CHECK=1` walks every reused arm again and joins every kept join again, compares (ignoring
the serial number that ends the name of a deferred disjointness obligation), and on a difference prints
`FORMALRV_VM_ARM_MEMO_CHECK: line N: ...` on stderr and ends the process with exit code 86. It must not be a refusal: a refusal
inside a parametric or widened walk is taken by that walk's fallback and the run would end with a normal verdict. (The first
form of the check did raise a refusal; it reported nothing inside parametric walks. Found on 2026-10-12 before any figure
was taken from it.)

**Which of these change a derivation and which only keep one.** The arm memo, the join and the two constant-factor changes
return what a walk would compute. The loop names also make two tables hold across walks of a loop that used to be relearnt
by each walk (`exact_call_lines`: a declined argument abstraction; `wide_failed`: a refused attempt under the loop's whole
range), and the refusal counting changes whether a later call is walked with parameters or exactly. In both cases each of
the two walks is one the VM already makes and is sound by itself; a figure could differ where the two differ (an abstracted
selector charges the largest arm of its range, an exact one the arms taken). The comparison that decides it is each paper's
listing under the default and under the switch.

**What an arm-cut listing is.** For timing and for comparing two binaries or switches where the full listing does not fit in
memory beside other work, every one-`case` gadget is cut to a chosen set of arm labels (a selector outside them selects
nothing). It is a different program of the same nesting: no figure from it is a Cain–Xu figure.

**Measured, 2026-10-12 (i9-13900F, one core; binary of commit `eb25d75e`, source digest c3df7995).**

| Run | Result | cpu | Memory |
|---|---|---|---|
| The whole one-zone listing (the compiler's output, md5 ec4a7ec0, 1,480 arms) at the paper point | ended by itself: `GADGET_BUDGET: cxModExp runtime: reservation 99553134567845640000 exceeds limit 4000000000000000000` at the program's call of cxModExp | 2,748 s (wall 2,872 s) | 8.8 GB |
| The same listing and point on the VM with the arm memo only | stopped by hand in the last step of the preparation, no refusal | 6,050 s without reaching cxModExp | 8.4 GB |
| The whole program, arms cut to 200, the read loop by distance, paper point (a scout: no figure) | the same refusal, same digits | 652 s | 4.3 GB |
| The whole program, arms cut to 200, at two reduced points whose runtime fits the contract (606 multiplications of 16 windows; 20 multiplications of 418 windows; an 11-trip inverse QFT) | RESOURCE_VALIDATED, findings complete | 663 s and 649 s | under 5 GB |
| The cut listing (first multiplication), arms cut to 178, point G1: as it is, in check mode, with the four switches set | RESOURCE_VALIDATED three times, equal in every field but the work counters; no check line | 556, 866 and 1,095 s | 4.1 to 4.3 GB |
| Gidney2025 current point; GE2021 | the recorded verdicts (the three work counters differ; Gidney2025 also with fresh loop names and with the four switches set) | 258 to 282 s; 1,627 s | 8.3 to 9.3 GB; 8.6 GB |

The first row is the VM's first verdict on the installed Cain–Xu program at the paper point: the exponentiation as compiled
spans 9.96e19 ns (3,155 years; one lookup-addition is scheduled at 195,888 s), above the 4e18 ns the contracts carry, which was
also the largest limit a contract could state while its runtime was read as a native integer (a contract's times are naturals
of any size since `f440548b`; the staged compiler's reader has the same limit). What the contracts should say is not a matter of
the VM. The runs of rows 3 to 5 were made by the Cain–Xu lane (formalrv-b2).

Where the time of the first row still is: the ladders, 1,080 of 2,748 s in fanLadderX alone. A one-`case` gadget is walked once
per call depth (a parametric walk's symbols carry the depth, so the arms' keys do), and a range of a register takes its own set
of arms, whose join is built from the kept arms each time (175 kept joins used against 194,163 arms reused). Keys free of the
depth and a join that does not pass over every window of every arm are the two changes left; the 18 walks of a ladder under an
abstracted selector, which are declined every time (the summary names the selector), are a third.

**The inverse QFT.** Its cost is not in these gadgets. A rotation is 320 to 412 items; a two-wire item gadget (2,690 to 5,376
lines) reaches a ladder's selector through both wires, so the wires stay numbers in its key, and it is walked once per pair
of wires: 3,029 values of the index times up to 31 distances times four item gadgets at 80 to 300 ms each, about 13 hours.
One item walk is 60% frame check and 25% operand evaluation with no single cost in either. Keeping an item's summary "for any
arm" would not be the same result: arms are not uniform (816 to 2,180 gates in fanLadderX), and alternatives are charged at
their largest. What removes the cost is the listing's form: with the read loop printed by distance (the index a loop symbol,
the distance loop's bounds numbers, no table index or placement product reading the index) the VM walks it by ranges of the
index; a hand-printed form of it was taken that way without a refusal (2026-10-12). The cost of a range is not measured yet.

## 2026-10-12: textbook Shor's constants: a `case` on a classical argument known by its interval

Textbook Shor (the Vanilla audit, `docs/design` and the audit folder are formalrv-53's) hands its classical constants to
gadgets as expressions: `for 0 <= w < bits: call !ctl!cAddModN(bits, 2, N, c*2^w % N, ...)`. The value is not affine in
`w`, so the callee receives it by its interval only (the rule for abstract classical arguments). The callee begins
`case 1 - (1 - cst):` (is the constant 0) and its callees select on each bit. Such a selector has no exact value and no
loop inside the callee owns the symbol, so no partition can give one: the walk refused, and the caller fell back to one
exact walk per trip, 16.8 million exact walks of the modular addition on the audit listing, about one cpu-second each.

**The rule.** A `case` whose selector cannot be evaluated, where every symbol the selector's names evaluate to is an
argument handed over by its interval, takes the selector by its interval: every arm whose label lies in it is charged, as
alternatives (the rule a selector that reads a universally bounded table has had since 2026-10-08). Where the interval
evaluator cannot give an interval either (a sum), every arm is charged. It is an upper bound over every value the argument
can have: every bit of every constant is charged as set, which is the figure wanted for textbook Shor (owner, 2026-10-12)
and what the compiler charges. Not taken: a lifted formal and the symbol of the table-argument rule
(`FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`, on in the Gidney 2025 audit), which are spelt with the same prefix; there the refusal
stands as before. `FORMALRV_VM_NO_ABSTRACT_CASE=1`: refused as before. The diagnostics file names each use,
`partitions N abstract-case line L`, and writes these lines whatever their rank.

**Measured.** On the reproducer (24 trips of 24 bits) the figures of the walk cut to single trips, in 8 summary nodes
against 169; at RSA-2048's size (2,049 trips of 2,049 bits) 8 nodes. On the Vanilla audit listing (formalrv-53's scout,
candidate binary, no figures taken): the rule is taken twice, at one line, and the modular exponentiation is walked in
156 cpu-s; the walk then stands in the inverse QFT, whose double loop is walked pair by pair (see "the inverse QFT"
above: the lever there is the loop's form, a compiler pass). The installed paper listings give the head VM's verdict, work
counters and diagnostics lines, and take the rule zero times. They were compared by pieces (a piece is the whole listing
with the program's body reduced to one of its top-level statements, as written): Gidney 2025's current point, 6 pieces of
6 equal; GE2021, 8 of 8, seven at the audit's inputs and the inverse QFT at two reduced registers (11 and 64 exponent
qubits; at full size that one piece is 26 of the listing's 27 VM minutes, and the exponentiation 32 cpu-s). What the
pieces do not exercise is the program's own frame holding its statements together; neither program has a `case` in its
body. The Cain–Xu one-zone listing (not installed) is compared after the landing.

## 2026-10-12: auditing by pieces (`--statement K`, `--root`)

A check or a measurement does not need the whole listing in the VM each time (owner, 2026-10-12). A **piece** is the
listing with the program's body reduced to one of its top-level statements, as written and at its own time; every gadget
that statement reaches is walked with the arguments the program gives it. `resource_vm --statement K` walks the K-th
statement only (1 is the first; a loop is taken with its body). The verdict is the reduced program's, carries
`program_statement` ("K/N"), and is refused under `--require-specs`: it is not a verdict of the listing. What the pieces
together do not exercise is the program's own frame holding its statements side by side (a statement that needs what an
earlier one allocated would not validate alone; none of the pieces below is such).

| Listing (audit's inputs and switches, head VM, `OCAMLRUNPARAM=s=8M,o=60`) | Pieces and their cpu time | Whole run |
|---|---|---|
| GE2021 | gePrepareRunways 4 s and 4 s, hadamards 3 s, a frame update 0.1 s, **gModExpIdealLoaded 32 s**, **gIdealIQFT over 1,700 s (stopped; 5 s at 11 exponent qubits, 27 s at 64)**, gExpAllMeasure 13 s, readout 13 s | 1,627 s, 8.6 GB |
| Gidney 2025, cell-decode point | the preparation loop 20 s, gApproxModexp 286 s (carries the program's peak), mzDescending 0.4 s, gGradientPrep 3 s, gQftMeasure 93 s and 82 s | about 350 s, 8 GB |

Two things the table shows. GE2021's VM time is its inverse QFT, walked pair by pair; the exponentiation is half a
minute. And a piece that is only repetition can be checked at a reduced register (the same gadgets and the same `case`
statements, fewer trips). The first use: the comparison of two VM builds for the abstract-`case` rule, 14 pieces in about
fifteen minutes at 1 to 3 GB beside other jobs, where the two whole pairs needed seventy minutes alone on the machine.
Scratch tools that cut a listing's text the same way and compare two builds per piece (every verdict field, the work
counters, the diagnostics lines) are not in the tree; the option replaces the cut, and for a top-level statement it gives
the cut text's verdict exactly, with the true listing line in a finding's `via`.

**A gadget below the top level: `--root "G(a, b, ...)"`.** The program's body is one call of the gadget G at time 0 with
these arguments (expressions over the listing's parameters and inputs, as in a call statement; `--root @FILE` reads the
call from a file, since a compiled listing's argument expressions can be longer than a command line: GE2021's call of its
exponentiation is 33,616 characters). The verdict carries `program_root` and is refused under `--require-specs`, like a
statement's. The arguments are the caller's to choose: the VM does not check that the program ever makes this call. On
GE2021, the program's own call of `gModExpIdealLoaded` given as a root has the peak, the statement count and the summary
nodes of `--statement 5`; its runtime is smaller by the statement's own start time. A gadget that uses storage its callers
allocate does not validate alone (the walk is made, the refusal comes at its end).

Open: summaries kept across runs so that a run walks only what changed.

## How to profile

* VM: `FORMALRV_VM_MEMPROF=FILE[:RATE]` writes an allocation profile by call stack (`Gc.Memprof`);
  with `FORMALRV_VM_MEMPROF_TIME=1` each sample is weighted by the CPU time since the previous one
  (a CPU profile sampled at allocation points; on Windows the clock moves in 15.6 ms ticks, so
  RATE 1e-4 is a good start). `FORMALRV_VM_DIAG=FILE` gives inclusive CPU per walked gadget.
  With `FORMALRV_VM_MEMPROF_LIVE=1` the file also has `live…` lines: the samples still reachable at exit, by the stack that
  allocated them, an estimate of what holds the heap; with `FORMALRV_VM_TIME_LIMIT=S` the VM stops itself after S cpu seconds,
  so the two give the heap at that moment (how the table of `defer_kind` was found).
* Compiler: `SYSC_PROFILE=1` (phase and per-gadget times); `SYSC_P6_ONLY=UNIT` with
  `SYSC_P6_ONLY_OUT=FILE` schedules one unit and its callees and writes its body, a byte-level
  check for a scheduler change.
  The `heap N MB` of those lines is what the runtime reports (`Gc.quick_stat`): the heap's size at
  the end of the last major cycle, not its size now, so it lags while a cycle is long and it
  includes garbage; the data that are live are what a full collection leaves.
  `FORMALRV_HEAP_BUDGET_MB=N` bounds the heap of a compile that does not fit otherwise
  (QEC_TO_SYS_PASSES.md, "A heap budget"); with `SYSC_PROFILE=1` each collection it forces prints
  what it left.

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
* **Cain–Xu:** the one-zone program compiles in 14.6 min and the VM (at `eb25d75e`) reaches
  its verdict in 47.9 min: a refusal of the exponentiation's runtime (9.955e19 ns). The VM
  before `5a09c933` stops after 2 h 26 min at `cxModExp`'s loop (`NONUNIFORM_LOOP`: a range of
  trips inside a residue class), and with a zone per window no binary gets through the
  exponentiation in a day. Half of the 47.9 min is still the fan ladders (each walked once per
  call depth and set of arms); the inverse Fourier transform, not reached, would take about
  13 h in the listing's present form. The record is in
  `FormalRV/Audit/CainXu2026/Resource/System/README.md`.

## 2026-10-13: matched source-to-VM desktop benchmark

A fresh run of the complete textbook Shor program at the RSA-2048 challenge
modulus (`a=3`, 4,096 exponent qubits, 2,049-bit arithmetic) completed in
**966.218 s (16.1 min)**, including all three compilation boundaries and the
whole-program VM walk. The strict VM returned `RESOURCE_VALIDATED`, with
`require_specs=true` and `full_resource_validation=true`. This is host
resource-analysis time, not the modeled time to execute Shor on quantum hardware.

The [data receipt](VM_COMPILER_BENCHMARK_2026_10_13.json) retains complete
arguments, environment, input/output and executable hashes, the raw compiler
report, and the VM's own verdict. The run used FormalRV `694a937f`, OCaml 5.3.0,
Windows 11 Home build 26200, and an Intel Core i9-13900F desktop with nominal
32 GB RAM (34,063,630,336 bytes reported as usable physical memory). The compiler
was configured for at most four workers; the VM used one. The existing Lean
expression normalizer's child-process execution is included in compilation time.

| Boundary | Wall seconds | Emitted UTF-8 bytes | Text lines |
|---|---:|---:|---:|
| `.prog -> .qppm` | 0.921 | 150,639 | 4,752 |
| `.qppm -> .qec` | 0.272 | 298,291 | 4,622 |
| `.qec -> .sysprog` | 698.364 | 8,494,818 | 50,212 |
| `.sysprog -> strict VM verdict` | 266.533 | - | - |
| Whole sequential pipeline, including interstage bookkeeping | **966.218** | | |

Times use an outer `System.Diagnostics.Stopwatch`, covering process startup,
file I/O, enabled compiler/VM checks, and exit polling every 250 ms. Subsecond
values are raw observations, not millisecond-accurate process times; the paper
rounds them to 0.1 s. This is one run on a shared desktop, without CPU pinning or
repeated-run averaging. It excludes tool installation, compiler/VM and Lean
library builds, proof development, and construction of the supplied input tables.
An earlier setup run using the lightweight `prepare_qppm` entry point was stopped
before compilation completed because that entry point omits the noise-contract
annotations; it is not part of this record. The measured run uses canonical
`main progc`, preserving those annotations.

Every emitted stage exactly matches the installed artifact (joined UTF-8 text,
LF line endings): `.qppm` MD5 `035ef99709aea5d1c8767239f7af3fc3`, `.qec`
`af3faef78e672ae9c4f6a5e5c6f457ac`, `.sysprog`
`55aa870c18f289966f69088722cde395`. Source, machine and execution-input SHA-256s
were unchanged before/after the run. The System listing has 61 gadget definitions;
40 reachable gadget contracts are checked. The VM visits 445,410 summary nodes,
while its dynamic-instruction upper bound is 1,637,065,119,393,679,496 (including
optional branches). The source's conservative Toffoli bound is 1,582,217,736,192;
the compiler and VM charge all constant bits as set. Text lines, summary nodes,
and represented dynamic instructions are distinct measures, not interchangeable
operation counts. Reusable gadget summaries and retained loops avoid flattening
the full exponentiation and inverse-QFT execution.

### Reproduction

Build the existing compiler tools `bin/main.exe`, `bin/prepare_qec.exe`,
`bin/qec_sys_staged.exe` and `ftq_vm/ocaml/resource_vm.exe` with OCaml 5.3.0.
From the repository root, let `$Compiler` name the compiler's built `bin` directory,
`$VM` the built VM executable, and `$Out` an empty scratch directory. Use
`FORMALRV_JOBS=4`, `FORMALRV_HEAP_BUDGET_MB=8000`, `OCAMLRUNPARAM=s=8M,o=60`,
`SYSC_CLEAN_MEMO=1`, `SYSC_PROFILE=1`, and
`FORMALRV_VM_STRUCTURE_LIMIT=40000000000`; leave
`FORMALRV_VM_ACTUAL_SERVICES` unset. There were no other inherited
`FORMALRV_*`, `SYSC_*` or `V44_*` overrides. The heap budget paces collection;
it is not a hard memory limit. Sampled working-set data in the receipt cover only
the principal process and are not reported as total memory bounds.

```powershell
& "$Compiler/main.exe" progc --out $Out FormalRV/Audit/Vanilla/Vanilla.prog
& "$Compiler/prepare_qec.exe" "$Out/Vanilla.qppm" --code surface --distance 27 --requires --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz -o "$Out/Vanilla.qec"
& "$Compiler/qec_sys_staged.exe" "$Out/Vanilla.qec" --machine FormalRV/Audit/Vanilla/Resource/Inputs/register_tiles.machine -o "$Out/Vanilla.sysprog" --maintenance background --point FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs --report "$Out/Vanilla.compile.json" --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,distance-loops
& $VM "$Out/Vanilla.sysprog" --json --validate-resources --require-specs --machine FormalRV/Audit/Vanilla/Resource/Inputs/register_tiles.machine --inputs FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs
```

The existing Vanilla resource guide explains the `distance-loops` representation
and the remaining semantic/physical-success boundaries. No compiler or VM rule
was changed for this benchmark, and no audit program was regenerated in place.
The strict verdict is resource admission at the supplied point; it is not quantum
state simulation or a physical-success certificate.

### Sizes of other recorded System listings

| Listing | UTF-8 bytes | Text lines | Joined-text MD5 | Scope |
|---|---:|---:|---|---|
| GE2021 retained listing | 7,118,492 | 35,011 | `c43296e03654c3ca258dd9f90ab0aada` | Historical 16.30-day resource point |
| Gidney2025 `Counterfactual_q1048k_reset_read` | 27,235,910 | 357,689 | `e25a9ac179dfd17d83d92d3653808332` | Retained 10.60-day resource point |
| CainXu2026 export from installed QEC | 706,115,555 | 7,453,581 | `0d49e288a71c4f7ba6664048fd418930` | Recorded compiler output; full validation pending |

The first two sizes were remeasured with the shared program-stage reader. The
Cain-Xu values and its 779 s compile time come from its `Resource/System/README.md`;
that export is not installed. Its separate one-zone listing (`ec4a7ec0`,
706,114,659 bytes) took 878 s to compile and 2,872 s wall to reach a VM
exponentiation-contract refusal, before reaching the inverse QFT. Neither that
refusal nor the mismatched historical GE21/Gidney2025 timing rows above support
an additional successful full-stack timing claim. The under-20-minute headline
is demonstrated by the matched Vanilla run only.
