# GE2021: gaps against the paper, and how they move with the machine

Gidney and Ekerå, "How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits"
(arXiv 1905.09749; source in `Library/1905.09749/source`). Written 2026-10-02 for the project owner's
review and updated 2026-10-04 for the installed listing, which is now compiled with the scheduler passes
`adaptive-pitch` and `independent-trips` (section 6.8). Figures of the listing before those passes appear
only as before/after comparisons. It builds on [the runtime attribution](RUNTIME_GAP_ATTRIBUTION_2026_09_29.md)
and [the faithfulness ledger](FAITHFULNESS_LEDGER.md), and corrects them in places (section 8).

Citations: `tex:N` is `main.tex` line N; `py:N` is `anc/estimate_costs.py` line N; `L:N` is line N of the
joined listing `GE2021.sysprog` installed on 2026-10-04. The scheduler passes change periods and offsets, not
lines: the listing before them has the same 35,011 lines, and each `L:N` names the same statement in both.
"The audit rule" is the project's rule: follow the authors' construction, charge every operation; an
omission is the paper's gap, a modelling choice of ours is ours.

## 1. Summary

> **Verification status (read first).** A figure in this report is called *VM-admitted* only when the
> independent resource VM (`ftq_vm/ocaml/resource_vm.ml`, commit 1679a493) walked the whole listing with
> full resource validation and returned `RESOURCE_VALIDATED`. Every other compiled figure is
> *compiler-checked*: accepted by the compiler's own checks only, and to be read as evidence, not as a
> verified result.
>
> - **Two soundness defects of the VM were found and fixed during this audit, and the installed listing
>   was re-validated with both fixes (2026-10-06).** Both are older than this audit. (1) A call inside a
>   loop whose argument is not affine in the loop index was summarised with one symbol, so a conflict
>   between trips could be missed (152 wrong admissions in 700 generated cases). (2) Two allocation sites
>   in one loop body whose addresses advance at different strides were never compared across trips
>   (smallest case: `ancilla[2k]` and `ancilla[3k+1]`, three trips), found by this audit's independent
>   check of the first fix. Neither under-counted a figure; each could overlook a qubit allocated or used
>   twice. With both fixes (VM commit 9351f04a) the installed 16.30 d listing is `RESOURCE_VALIDATED` again
>   with every reported field identical to the earlier admitted run, so its admission rested on neither
>   defect. The second fix was checked independently on about 2,400 colliding listings (none admitted) and
>   costs some legitimate loops (31 clean listings of 1,100 refused). **The sweep points admitted before
>   the fixes (`route_10`, `routebw_x0.1`, `magic_270000`, `paper_literal`) have not been re-run** and stay
>   "admitted before the fixes, re-validation pending". Design records:
>   `docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md`.
> - **A third soundness defect of the VM was found and fixed (2026-10-06).** When the VM reused a gadget's
>   summary at another address, a site the gadget addresses at a fixed position, or a cell placed by one
>   parameter inside a gap of another parameter's range, could be moved or dropped, so a real conflict on it
>   validated, and a classical-memory figure could be under-counted (193 bits instead of 197 on a witness).
>   Found by this audit's independent review of an unrelated VM change; the fix (decline reuse in those
>   shapes) passed this audit's independent attack (3,550 generated listings per mode, 0 differences from the
>   VM with reuse switched off; the unfixed VM differed on 114). Installed with the peak-qubit staircase as VM
>   commit 14fe0459; **the installed 16.30 d listing is `RESOURCE_VALIDATED` on it with every figure equal to
>   the earlier admitted run.** GE2021's shapes were not exposed.
> - **A fourth soundness defect of the VM is open (found 2026-10-06 by the VM owner's differential
>   campaign, not yet fixed).** In a loop, a trip that reads a classical record written by a LATER trip
>   is not checked for that record being decoded in time: the VM only tests a later trip reading an
>   earlier trip's write. The loop form validates where the same program written out is refused
>   (`RECORD_UNDECODED`). Whether a pipelined loop of GE2021 reads a record at a larger index than its trip
>   writes is being scanned by the VM owner. This is a causality check, not a resource figure, but the
>   VM's verdict covers it. A fix covering two of its three forms is installed (VM commit a10cb1c0, by the VM
>   owner's decision, before this audit's independent attack); the third form (a call that writes and reads
>   back a bit another statement rewrites in between) is still open. On that VM the installed listing is
>   `RESOURCE_VALIDATED` with every figure identical to the earlier admitted run (the exposure test: the two
>   fixed forms do not touch GE2021). **What remains open for the admission:** the third form, which has no
>   fix yet, and this audit's independent attack on the installed fix.
> - **That attack (2026-10-07) found the fix incomplete, and two more defects.** The fix holds in its own
>   scope (0 wrong admissions there in 3,000 random cases, against 156 before it). But (A) a record read
>   that the trip's own write covers is never compared with other trips' writes and decodes (a sliding-window
>   decode in a pipelined loop validates where its written-out form is refused), and (B) the arms of a
>   `case` statement have their times counted twice, so a record read or a qubit use inside an arm lands late;
>   B admits a real double use of a qubit (`QUBIT_BUSY` written out). All three papers contain `case`
>   statements of the affected shape. B's fix (this audit's) is installed as VM commit 067ead42; on it the
>   installed listing is `RESOURCE_VALIDATED` with every figure identical, so B did not touch GE2021. A fix for A
>   (with this audit's one-line completion) is in the VM owner's gate. **GE2021's VM admission is provisional on
>   A and the open third form.**
> - **The installed 16.30 d listing is VM-admitted (2026-10-05).** The VM's own runtime upper bound is
>   1,408,696,391,683,647 ns, equal to the compiler's figure to the nanosecond. The VM's peaks, with the
>   background maintenance of the 9,493 data blocks included: 16,096,437 of 22,325,184 qubits (72.1%),
>   11,581 of 14,238 decoders (81.3%), classical data 77.0%, parallel gates 74.7%, ancilla bandwidth
>   69.4%, routing bandwidth **99.70%**.
> - **Sweep points.** The column "Independent VM" of the table in section 6.2 gives each point's verdict.
>   5 of the 48 points (the baseline included) are VM-admitted, 1 refused, 42 not run yet.
>   Every admitted point has a VM bound equal to the compiler's figure. **The VM refused the point
>   `optimistic`** (classical data load of `cxCascade` 21,094,860 against 20,730,528 bits/µs), which the
>   compiler had accepted at 9.11 d: that figure is withdrawn until the cause is settled (a real
>   overload of the schedule, or an over-count of the VM; under triage). A point marked "not run yet" is
>   compiler-checked only. One VM run takes 1.2 to 2.3 hours and they run one at a time. The sweep is
>   paused: the remaining points will be walked in the VM's default mode once every gadget carries a
>   generated contract (section 7, U2).
> - **What the VM checks.** Physical register bounds, allocation and release identities, exclusive qubit
>   use, every machine capacity, and the gadget and program budgets, with conservative loop and call
>   envelopes. It does not check quantum semantics, classical record causality, or that every two-qubit
>   gate has a route before it; the last is checked by the compiler (C4, L1) only, because the Python
>   VM, which has that rule, cannot walk a listing of this size.
> - **Run mode.** `FORMALRV_VM_ACTUAL_SERVICES=1`: each gadget is charged its measured service demand.
>   In its default mode the VM charges each gadget's declared contract instead and refuses this listing
>   at `relocMajChain`'s contract envelope. The admission is therefore of the schedule as written, not of
>   the declared contracts.
> - **The VM was refined to reach this result.** The unmodified VM refused the listing six times. Each
>   refusal was traced to an over-count of the VM, not to a violation in the listing, and removed by a
>   general refinement (F1 to F6) with a reproducer and a negative control; an independent review found
>   one unsound cache in the refinements, which was fixed before the admitting run. The 591 corpus
>   programs give identical verdicts before and after. Record:
>   [`VM_ADMISSION_RESULTS_2026_10_05.md`](VM_ADMISSION_RESULTS_2026_10_05.md),
>   [`VM_ADMISSION_CHECK_2026_10_05.md`](VM_ADMISSION_CHECK_2026_10_05.md) and
>   `docs/design/VM_GE2021_REFINEMENTS.md`.
> - **Not covered.** No Lean theorem covers the listing's timing. The 23.94 d listing before the
>   scheduler passes was never admitted. The 13.60 d variant with unrouted rounds (section 7, U3) is
>   compiler-checked only.
>
> The findings that do not depend on our schedule stand on their own: the paper's unstated system
> requirements (section 6.4), the sound runtime floor on the paper's design (section 6.5), the
> idle-feasibility verdicts (section 6.2, a static calculation independent of the scheduler), and the
> logical counts and Lean proofs of the `.prog` and `.qppm` stages.

1. **The compiled program takes 16.30 days per run on the paper's board; the paper's own model gives
   5.05 hours per run.** The ratio is 78. Before the two scheduler passes the figure was 23.94 days, a ratio
   of 114. The title's "8 hours" is 5.05 h divided by a 69% success chance (7.3 h), rounded up.
2. **The gap is in time, not in gate counts.** Our program has 2.715 × 10⁹ Toffolis against the paper's
   2.698 × 10⁹ (ratio 1.006) and the same parameters (windows 5/5, runway spacing 1,024, padding 38,
   n_e = 3,029).
3. **The paper's time model has two machine inputs and three terms.** One lookup addition costs 2,123
   reaction times plus 1,087 half-distance cycles (`py:306-310`). The script has no term for routing,
   Clifford gates, row moves, decoder throughput, the lookup's fan-out onto the output register, the QFT
   rotations or preparation. Routing and factories are charged as board area only. The unary-iteration
   nodes are timed at d/2 cycles each.
4. **One lookup addition takes 2.742 s compiled, against 35.9 ms in the paper** (section 5; 4.044 s before
   the scheduler passes):

   | Part of the 2.742 s | Size | Whose |
   |---|---|---|
   | Hand-assembled floor for the paper's program on our machine model | 0.055 s (1.5 × the paper) | 1.42 the paper's double-speed lookup, which has no circuit; 1.07 our routed round |
   | Causes identified in our compiler: the magic state requested inside its step (0.249 s, measured), serial frame updates (0.168 s), worst-case slots (about 0.05 s) | about 0.47 s | ours |
   | Terms set by two machine numbers of ours: member extraction bound by routing bandwidth (0.396 s), the leaves' decode input at our decoder bandwidth (0.078 s) | about 0.47 s | our modelling choices; the paper gives neither number |
   | Remainder: surgery, decoding and uncomputation in the unary-iteration nodes, the leaves' fixed parts, the adder chains beyond the floor, the unlookup | about 1.75 s (32 × the floor) | open: the paper gives no schedule for these; our compiler has an admitted limitation in the same place (section 5) |

   The two scheduler passes removed 1.302 s per lookup addition that had a cause in our compiler: the
   leaf's pitch artifacts (0.917 s), the two adder pieces run one after the other (0.381 s), and 0.004 s
   of smaller pitches in the nodes and the unlookup. So the
   paper's 36 ms is unsubstantiated, and it is also not refuted: of the 2.742 s left, about a third has a
   cause on our side, and the open remainder is 49 times the paper's figure.
5. **The gap moves strongly with the machine** (section 6; the baseline and 47 machine points, each a full
   recompile with the installed options). The paper's runtime responds only to cycle time and reaction
   time. The compiled runtime responds weakly to reaction time and strongly to numbers the paper never
   states.
   - Reaction time 1 → 10 → 100 µs: the paper goes 2.7 → 5.4 → 32.3 h, the compiled program 15.3 → 16.3
     → 27.2 d. The gap is 135, 72 and 20.
   - Route latency 10 → 100 → 1,000 ns: compiled 36.3 → 16.3 → 24.8 d (non-monotone).
   - Magic-state latency 13.5 → 135 → 270 µs: compiled 14.8 → 16.3 → 19.0 d; the paper does not move.
   - Routing bandwidth × 10 → × 1 → × 0.1: compiled 14.3 → 16.3 → 38.9 d; the paper does not move.
   - Frame-update time 10 → 40 → 400 ns: compiled 15.6 → 16.3 → 25.3 d; the paper has no such term.
   - Cycle time (all primitive times × 2): compiled +46.5%, the paper at our round +40.8%. The gap goes
     from 72 to 75.
   - One factory instead of 28: +45%. The two adder pieces no longer fit at once and add in sequence again,
     and each chain's pitch becomes its whole trip.
   - 18 of the 47 points cannot keep the program's idle data alive at the listing's round (section 6.2).
     Every machine below the idle board's demand (about 6.7 M gates in flight, 9,500 decoders,
     0.74 TB/s of syndrome data for our 9,493 data blocks) is one of them; its compiled figure is not a
     run time.
   - The paper-literal machine (1 µs round, every block decoded in 10 µs) gives 12.94 d, a gap of 62.
   - Our most optimistic machine gives 9.11 d. No machine tried brings the compiled figure within a
     factor of 43 of the paper's 5.05 h.
   - **With less compiler overhead, the machine numbers matter more.** Against the baseline, route
     latency 10 ns costs +122% now and +71% before the passes; routing bandwidth × 0.1 +138% against +82%;
     frame-update time 400 ns +55% against +38%; reaction time 100 µs +67% against +46%. Part of this is
     the smaller baseline: frame update adds the same 9.0 d both times and reaction time nearly the same
     (10.9 d now, 11.0 d before). The
     rest is lost parallelism: where a machine number leaves no room for both adder pieces at once, they
     add in sequence again (route 10 ns adds 20.0 d now against 17.1 d before). Magic-state latency is the
     exception (+16% at 270 µs now, +18% before): with the pieces in parallel only one chain's wait counts.
6. **At 16.30 days, distance 27 no longer protects the computation.** The paper's error law gives 12 to
   13 expected logical failures per run at our duration (17 to 19 at the 23.94 d before the passes),
   against 0.18 at the paper's 5.05 h. A consistent estimate needs distance 31 to 33, which enlarges the
   machine and lengthens every merge. This coupling is not in our figure (section 4.3).
7. **Our own figure has open points** (section 7). The independent VM admits the installed listing
   with the same runtime and a peak of 16.10 M qubits, in its measured-services mode only. Still open:
   the sweep points the VM has not walked yet, the declared contracts (default VM mode), routing at
   99.70% of capacity, and the absence of a Lean theorem for the timing.

## 2. What was installed

| Item | Value |
|---|---|
| Stage folder | `FormalRV/Audit/GidneyEkera2021/GE2021.sysprog/`: header, 66 gadget files, `main.sysprog`, and the build list `sources` |
| Source of the text | the staged compiler's listing of 2026-10-04, compiled from the installed `GE2021.qec` with the 14 options of section 9 plus `adaptive-pitch,independent-trips` (owner decision of 2026-10-04); scratch copy `compiler/_scratch/ge2021-gaps-20261002/v2/ge.sysprog` |
| Compiler | built from a snapshot of the working tree at HEAD e3dda447 (`compiler/_scratch/ge2021-gaps-20261002/v2/wt/compiler`; uncommitted files listed in `v2/wt/UNCOMMITTED.txt`); the binary `v2/qec_sys_staged.exe` (md5 `acef87f62bcf90b8e52998409a037b37`) is that build's. Committed HEAD alone (`v2/head/compiler`) does not build: the shared compiler files carry other sessions' uncommitted changes |
| Split | `scripts/program_sources.py split`; the join equals the source file (md5 `c43296e03654c3ca258dd9f90ab0aada`, 7,118,492 bytes) |
| Provenance check | compiled twice from the installed `GE2021.qec`, without and with `--point execution.inputs` (`v2/ge.run`, `v2/gept.run`, about 16 minutes each); the two listings are byte-identical |
| Program bound | 1,408,696,391,683,647 ns = 391.305 h = 16.304 d: the listing's declared span evaluated by `Tools/sysprog_span.py` at `Inputs/RuntimeGap/execution.inputs` |
| Checks printed by the compiler (with `--point`) | C2: 1,456 helper checks and 115 merges (120 aliasing cases) match the declared code; 2 merges with a symbolic index checked at one representative; C4: 67 units; C5: 3,183 allocation separations proved, 23 not proved; C6 capacity: 1,126 segments; C6 qubits: the data register is 6,920,397 of the machine's 22,325,184 qubits at the point (live ancillas not included); C6 trips: 297,805 conflicting trip pairs proved in order, 25 loops not compared, 0 not proved, 2,488 trip pairs unverified in 23 loops of 6 units (the summary line calls them "overlapping loops"; section 6.8); C6 spans: 34,014 ends proved; L3: 706 decode bands, 5,474 orders proved, 0 open |
| Side condition printed for the new passes | `gRunwayAdd`: the trips of the loop over `p` (calls `relocAdder`) touch disjoint cells at every distance, proved by P6 (`independent-trips`); up to 6 at once |
| Listing replaced | the 23.94 d listing of 2026-10-01 (`compiler/_scratch/sysc/LR32y.sysprog`, md5 `92ab19f378c4e4caf15d309a31ae6be3`, 6,822,722 bytes), compiled without the two passes; its folder is kept in `compiler/_scratch/ge2021-gaps-20261002/v2/old_GE2021.sysprog` |
| `#` comments in the listing | none |
| `scripts/check_audit_layout.py` | passes (2026-10-04) |

**The stages chain.** The installed `GE2021.qec` was until 2026-10-04 an older, plain lowering (T magic
states, no AutoCCZ, no carried `requires`). formalrv-45 regenerated it with the recipe of section 9
(f5e28e89, approved by the owner). The installed listing is compiled from that `.qec`, so
`GE2021.qppm` → `GE2021.qec` → `GE2021.sysprog` reproduces from the audit folder, and
`scripts/regenerate_paper_listings.py` does the last step (section 9).

## 3. Which paper number to compare against

The paper carries two estimates and says so (`tex:929-932`, "we have been sloppily rounding quantities up").

| Quantity | Section-2 walk-through | Script (behind the title and the section-3 table) |
|---|---|---|
| Level-1 / level-2 distance | 17 / 27 | 15 / 27 |
| Board | 226 × 63 tiles, about 23 M qubits (`tex:911`, `tex:927`) | 198 × 62 tiles, 19,248,768 qubits, printed as 20 M |
| One lookup addition | 37 ms (`tex:875`) | 35.90 ms = 21.23 addition + 13.81 lookup + 0.86 unlookup |
| One run | "approximately 7 hours" (`tex:888`) | 5.046 h (505,965 lookup additions) |
| Retry risk | 27% topological (`tex:913`), 6.4% distillation (`tex:895`, quoted from another paper's spreadsheet) | 31.0% = 17.7% topological, 14.7% distillation, 0.77% approximation, 1% post-processing |
| Expected time with retries | "roughly 1.4 times" (`tex:917`), so about 10 h | 7.31 h (the table prints 0.31 days; the title rounds to 8 hours) |

This report compares per run, against the script's **5.05 h** and **35.9 ms**: our bound is per run, and
the script is what the paper's table reports. Against 7 h the ratio is 56, against 8 h it is 49 (82 and 72
before the scheduler passes). Earlier reports of ours used 5.2 h, 7 h, 8 h and 37 ms in different places.

Our machine `Inputs/RuntimeGap/paper_route100.machine` is the section-2 board (226 × 63 × 1,568 =
22,325,184 qubits, 28 factories), not the script's 19.25 M board.

## 4. Gap map

Classes: **P** the paper asserts or omits; **M** our modelling choice (a machine number or rule of ours);
**C** our compiler or checker; **S** our source program; **O** open.

### 4.1 Time

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| T1 | Lookup at d/2 cycles per table entry through "double-access hallways": a to-scale figure and a citation, no circuit for two concurrent merges on one output row | P | 13.8 of the paper's 35.9 ms; our floor is 55 ms without the doubling and 38.5 ms with it | `tex:785-787`, `tex:870`; `py:308-309` |
| T2 | Unary-iteration nodes: 1,023 AND computations (each a magic state) and 1,023 uncomputations per lookup. The paper times each node at 13.5 µs with no reaction term | P for the missing schedule; C for most of the size (T16, T17) | compiled 953 µs per node, 0.975 s per lookup addition, 35% of the program (24% before the scheduler passes, which leave the nodes nearly unchanged: 956 µs before) | `tex:594`; `py:292`, `py:309`; `L:18935-20870` |
| T3 | Lookup leaves: each of 1,024 entries writes up to 2,048 output bits through one multi-target merge. The paper has no time term for it | P for the missing term; M for our cat-state product measurement; C for T15 (now fixed) | compiled 1.063 ms per leaf, 1.089 s per lookup addition (1.959 ms and 2.006 s before `adaptive-pitch`) | `tex:797`; `L:20871-21113` |
| T4 | Reaction-limited adder: one reaction time per Toffoli, Cliffords free, AutoCCZ states delivered on time. The layout is figures and a citation to another paper | P for the claim; C for the pitch (T16); the factor 2 (T19) is fixed | paper 21.2 ms; compiled 0.384 s per lookup addition, the two pieces in parallel (MAJ pitch 103.25 µs, UMA pitch 257.6 µs); 0.765 s before, the pieces in sequence | `tex:782`, `tex:872-873`; `py:307`; `L:29351`, `L:34377` |
| T5 | Reaction time is one constant, 10 µs; no decoder count, bandwidth or queueing | P for the missing decoder model; M for our sizes | our decode times: 10 µs for small records, 37 µs for one block's 27 rounds, 64 µs for two blocks, from our `decoder_bandwidth` of 728 bits/µs | `tex:75`, `tex:1817-1818`; `py:71` |
| T6 | Routing. Address qubits: undiscussed, "negligible cost". Data in the lookup and adder: charged as area (eight routing rows, hallways, factory gaps) and drawn, with no time term | P | every compiled round carries a 100 ns route; the leaves' member extraction is bound by routing bandwidth (0.396 s per lookup addition) | `tex:786`, `tex:804`, `tex:1029-1031` |
| T7 | Row rearrangement between the lookup and addition layouts, twice per lookup addition. The text folds it into "approximately 1 millisecond" without a derivation; the script has no term | P | not compiled either: our layout is logical and moves no rows | `tex:785-790`, `tex:874`; `py:306-310` |
| T8 | Measurement-based unlookup: 64 steps at d/2 cycles (0.86 ms) | P for the missing schedule and the uncharged classical fix-up latency; S and C for the size | compiled 0.291 s per lookup addition: our 1,024-cell parity grid at 189 µs per cell (0.194 s) and the power products (0.087 s) | `tex:595`, `tex:794`; `py:293`; `L:21115`, `L:34881` |
| T9 | Magic-state supply: 14 factories per piece give one CCZ per 9.64 µs against one consumed per 10 µs; no rejection, no buffer | P | 3.6% margin | `tex:799-800`; `py:240-241` |
| T10 | QFT rotations: "we ignore this cost" | P for the omission; S for the size | compiled 4.56 h. Our source has a coherent inverse QFT with 2,553,828 controlled rotations, of which 89,940 (distance at most 30) are synthesized and timed. The paper has about 3,029 classically controlled rotations | `tex:1014`; `L:34888`; `gIdealIQFTRead.prog:3-5` |
| T11 | Coset and runway preparation: "negligible" | P for the omission; S for the construction | compiled 0.89 h; 17.7 M Toffolis (0.65%) | `tex:1007-1008`; `L:35004-35005` |
| T12 | Integer windows: the script uses one global ceiling for the lookup-addition count | P | 506,616 against 505,965 (+0.13%) | `py:171-172` |
| T13 | Our round is 1,175 ns, not 1,000, because every two-qubit gate is routed (owner decision) | M | 1.175 on cycle-bound terms; 1.07 on the floor | `L:7-8` |
| T14 | Route latency (100 ns), routing bandwidth (2,834,944 qubits/µs), decoder bandwidth (728 bits/µs), decoder count, frame-update time (40 ns) and the split of the 1 µs cycle into primitive times are our numbers. The board derivation of 2026-09-26 gave a 1,000 ns route; 100 ns was chosen later and is the minimum of our own sweep (30 and 300 ns are slower) | M | section 6 | ledger 1079-1099 |
| T15 | Compiler pitch artifacts in the leaf. Before the passes: every cat layer was charged 2,047 ns of stagger, twice the widest real layer (0.679 s); the fan-out had a 3 ns stagger from the scheduler's 512-trip search cap (0.170 s); 1 ns and 5 ns staggers added 0.067 s. **Fixed by `adaptive-pitch`**: a loop whose trips provably never conflict runs them all at once when the machine has room; these periods are now 0 at GE2021 | C, fixed | removed 0.917 s per lookup addition (leaf 1.959 → 1.063 ms) | `L:20991-20992`, `L:21023`, `L:21055`, `L:21075`; e3dda447 |
| T16 | The magic state is requested inside the step that uses it. Both adder chain pitches are pinned to its arrival: above 135 µs they move one for one with the latency (at 270 µs MAJ 238.25 µs, UMA 392.6 µs); at 67.5 µs and below they are merge-bound (51.45 µs and 205.8 µs). Each node's term moves one for one with the latency at every point tried | C (encapsulation rule) | measured: a 13.5 µs latency saves 0.249 s per lookup addition (nodes 0.124 s, adder 0.110 s, power products 0.015 s); a 270 µs latency adds 0.441 s. Before the passes 0.36 s and 0.73 s: the adder's wait then counted once per piece | `L:27007`, `L:29351`, `L:34377`; sweep |
| T17 | A recursion step cannot overlap its children | C, admitted | the design document books the whole node term to it: 35% of the program now, 24% before the passes (they do not change it; the other terms shrank) | `docs/design/QEC_TO_SYS_PASSES.md` §4.6c |
| T18 | Worst-case charging: every table bit set, every guard taken, loops at their widest trip | C, conservative | power products hold 60 and 70 slots for 26 ANDs: about 0.05 s per lookup addition | `L:22394`, `L:22645`, `L:23792` |
| T19 | The two runway pieces added one after the other; the paper runs them in parallel. **Fixed by `independent-trips`**: the compiler proves the pieces' cells disjoint and runs them together when both fit the machine (up to 6 at once at the baseline). On machines where two pieces' contracts do not fit, they still add in sequence (section 6.2) | C, fixed | removed 0.381 s per lookup addition (adder 0.765 → 0.384 s) | `L:34921`; `tex:820` |
| T20 | Frame updates in a leaf are serial, 80 ns per target | C | 0.168 s per lookup addition | `L:21110-21113` |

### 4.2 Space

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| Q1 | "20 million" is 19.25 M rounded up; the section-2 board is 22.3 M. Routing rows: eight in the text, six in the script | P (disclosed) | 16% between the paper's two figures | `tex:804`, `tex:927`; `py:251` |
| Q2 | The script's board is a bounding-box formula. The text's board has to-scale figures placing registers, factories, hallways and the unary-iteration band. Exponent qubits and T factories are on neither | P | not quantified | `py:227-262`; `tex:816-860` |
| Q3 | Abstract logical qubits 3n + 0.002 n lg n = 6,189 undercounts the paper's own padding (228 pad qubits against 45) | P | 3%; does not reach the physical estimate | `tex:78` |
| Q4 | Our program holds a 3,030-wire exponent register for the whole run; the paper recycles O(lg n) exponent qubits | S | 9,493 logical qubits against 6,189 (1.53); 6,463 without the exponent register (1.04) | `main.spec.prog:62-63`; `tex:608` |
| Q5 | Peak physical qubits of the installed listing | O | not known. Data blocks are 6,920,397 qubits (the compiler's C6 qubits line); with one maintenance ancilla set per block, 13.8 M. Running the two pieces at once adds about 1.13 M (section 7, U2) | section 7 |
| Q6 | Factories in use at once | C, estimate | not measured. The adder pieces' contracts allow 4 factories each, 8 with the two pieces at once; 14 factories give the same span to the nanosecond. The paper's 28 exist to feed two parallel reaction-limited adders | `L:29351`, `L:34377`, `L:34921` |

### 4.3 Errors and success probability

| # | Gap | Class | Size | Evidence |
|---|---|---|---|---|
| E1 | The paper's error budget is tied to its runtime: topological error = idle cells × cycles × 10⁻¹⁵. At our duration (1.20 × 10¹² rounds of 1,175 ns) the same law gives 11.7 expected failures per run on the script's 9,728 cells, and about 13 on the section-2 board our machine declares (17.1 and about 19 at the 23.94 d before the passes). The paper's value is 0.18 | P's law applied to our time: O | d = 27 is insufficient at 16.30 d. At the same duration d = 31 gives about 0.12 and d = 33 about 0.012, before the longer merges are recompiled | `py:85-88`, `py:315-318` |
| E2 | The paper's d = 27 point has no slack in its own model: with the design fixed, the retry risk is 46% at a 10 µs cycle and 92% at a 100 µs reaction. The paper calls d = 27 "pushing the limits of feasibility" | P (disclosed) | section 6.1 | `tex:916`; script run |
| E3 | Post-processing success "above 99%" is cited from Ekerå and entered as an assumed 1% | P | ours: the exact part 1 − ehTail − 2⁻⁸ ≥ 0.99 is proved at a certified RSA-2048-shaped witness (numerically 0.99195). The artifact's bound is 0.99 − E − L, and the printed-spec theorem is not instantiated at RSA-2048 | `tex:490`; `py:287`; `Semantic/Validation/PaperPointRequires.lean:145-152` |
| E4 | Text and script disagree on the Ekerå–Håstad instance: the text needs p + q < 2^m, the script uses m = 1,023 | P (deferred to Ekerå's appendix A.2.1) | closed on our side by the A.2 offset reduction | `tex:479`, `tex:499-501`; `py:451-454` |
| E5 | Approximation error: 2√ε in the text, 4√ε in the script; 0.1% in the text's example, 0.77% at the reported point | P | ours: 2⁻⁸ = 0.39%, proved | `tex:757`; `py:175` |
| E6 | Distillation error: the text quotes 6.4% at level-1 distance 17; the script gives 0.54% there and 14.7% at the reported distance 15 | P | — | `tex:895`; script run |
| E7 | Our printed logical-noise term `(1 + pL)^(N_L) · (1 + pT)^(N_T) − 1` is vacuous at RSA-2048 | C | the location-based bound is proved but not printed, and is counted only for the readout component | ledger, logical-noise section |
| E8 | The resource point and the proved success point are different parameter points. `execution.inputs` has placeholder Ekerå–Håstad values, g = 3 and a 9,493-wire layout. The Lean point has g = 5, a certified witness N and a 46,608-wire layout | S | no effect on timing; the 0.99 bound is not stated at the resource inputs | `execution.inputs:22-34`; `PaperPointRequires.lean:53-62` |
| E9 | Our figure carries no retry term at all. The paper charges distillation and topological error to its retry risk | C | — | section 7, U6 |

### 4.4 What the paper does construct or charge

For fairness:
- the arithmetic decomposition and its closed-form counts (`tex:503-523`, `tex:698-731`);
- the runway fold circuit (`tex:611-633`) and the approximation bound (`tex:734-759`);
- the patch size, and the topological error charged over every non-factory cell for the whole run;
- the factory count and footprint for the reaction-limited rate, the AutoCCZ fix-up rows, the routing rows
  and hallways, all as area (`tex:786`, `tex:799-806`; `py:197-262`);
- to-scale layout figures and a row-over-time figure (`tex:765-777`, `tex:816-860`);
- a distillation error model and the retry accounting (`py:105-148`, `py:326-360`);
- a script that reproduces its table.

The authors call the estimate approximate (`tex:400-402`) and the address routing undiscussed.

## 5. Where the 16.30 days go

| Level | Span | Share |
|---|---|---|
| Program | 1,408,696,391,683,647 ns | 100% |
| Modular exponentiation: 506,616 lookup additions at 2,741,771,799 ns | 1,389,025,461,722,184 ns | 98.60% |
| Inverse QFT: 89,940 rotation sites, each one two-qubit and two one-qubit rotations, sequential | 16,417,932,612,575 ns = 4.56 h | 1.17% |
| Coset and runway preparation (two calls) | 3,212,800,009,728 ns = 0.89 h | 0.228% |
| Runway fold and unfold | 40,182,769,200 ns | 0.003% |

The ratio 78 is 76.4 (one lookup addition: 2.742 s against 35.9 ms) × 1.014 (QFT and preparation) ×
1.001 (the lookup-addition count, T12). Before the scheduler passes it was 112.6 × 1.010 × 1.001 = 114. The
passes shortened only the lookup additions, so the QFT and the preparation now weigh a little more.

One lookup addition (`fast_span.py --terms gLaRwAtLoaded` on the listing at the inputs):

| Component | Compiled | Before the passes | Paper | What sets the compiled time |
|---|---|---|---|---|
| Lookup, 1,023 unary-iteration nodes × 953 µs | 0.975 s | 0.978 s | 13.8 ms for the whole lookup | per node: the 135 µs magic latency, three 27-round merges, decodes (a tenfold decoder bandwidth saves 184 µs per node), then the uncomputation |
| Lookup, 1,024 leaves × 1.063 ms | 1.089 s | 2.006 s | | per leaf: fixed parts 388 µs, member extraction 387 µs (189 ns × 2,047 members, routing-bound), frame updates 164 µs, decode input 76 µs, the cat rounds' routes and CNOTs 49 µs |
| Addition, two pieces in parallel | 0.384 s | 0.765 s (in sequence) | 21.2 ms | per piece: 1,060 MAJ steps at 103.25 µs and 1,059 UMA steps at 257.6 µs, both pitches pinned to the magic-state arrival (T16), plus a 1.97 ms fixed part |
| Unlookup | 0.291 s | 0.292 s | 0.86 ms | 1,024 cells × 189 µs; power products 0.087 s |
| Other fixed parts | 0.003 s | 0.003 s | 0 | window copies and set-up |

The same 2.742 s by cause. The sizes come from the listing's terms and, where marked, from the sweep. They
are not strictly additive (T16 and T18 overlap in the power products).

| Cause | Size | Class |
|---|---|---|
| Floor: 1,024 × 27 × 1,175 ns + 2 × 1,061 × 10 µs + about 1 ms | 0.055 s | P and M (T1, T13) |
| Magic state requested inside the step (T16); measured at a 13.5 µs latency: nodes 0.124 s, adder 0.110 s, power products 0.015 s | 0.249 s | C |
| Serial frame updates (T20): 80 ns × 2,048 targets × 1,024 leaves | 0.168 s | C |
| Worst-case slots (T18) | about 0.05 s | C |
| Member extraction bound by our routing bandwidth: 189 ns × 2,047 members × 1,024 leaves; halving the bandwidth adds 0.35 s (measured) | 0.396 s | M |
| The leaves' decode input at our 728 bits/µs: 75,994 ns × 1,024 leaves | 0.078 s | M |
| Remainder | about 1.75 s | open |
| For comparison, removed by the scheduler passes: the leaf's pitch artifacts (T15, 0.917 s), the pieces in sequence (T19, 0.381 s), and smaller pitches in the nodes, the unlookup and the fixed parts (0.004 s) | 1.302 s | C, fixed |

The remainder is the nodes' surgery, decoding and uncomputation beyond the magic wait (0.85 s), the leaves'
fixed parts less the floor's cat rounds (0.41 s), the adder beyond its floor and its magic wait (0.25 s),
and the unlookup beyond T16 and T18 (0.23 s). The design document books the node term to T17, an admitted
compiler limitation. Decoding runs through all of them: a tenfold decoder bandwidth saves 0.380 s per lookup
addition (nodes 0.188 s, leaves 0.132 s, unlookup 0.060 s; the adder's pitches do not move, and its fixed
part saves 0.13 ms), and only the leaves' decode input (0.078 s) is counted above as a machine term.
Counted as before the passes, with the measured 0.380 s as the decoder term, the remainder is 1.44 s,
against 1.33 s before the passes. The difference is the adder's magic wait, which T16 counted once per serial piece before.

**What the floor is.** The 55 ms is assembled by hand: every lookup entry one d-round merge, every adder
Toffoli one 10 µs decode. No schedule that reaches it has been exhibited, by the paper or by us. With the
compiler's own decode convention (37 µs for a block's 27 rounds at 728 bits/µs) the adder term alone would
be about 79 ms. We know of no rule of our machine model that excludes a schedule near the floor.

**Whose is the remainder.** Our earlier records disagree: the consolidation note (2026-09-30 entry) called
everything above 1.4 × 1.06 "our schedule"; the attribution report assigned 88× of 110× to the paper. The
numbers above support neither extreme:
- The paper states timings for a schedule it does not give. Under the audit rule the compiled cost of what
  it does give is the finding, and the 36 ms is unsubstantiated.
- Two compiler causes worth 1.30 s per lookup addition were found and removed (section 6.8). Of the
  2.742 s left, 0.94 s has an identified cause on our side, and the best machine we tried still leaves
  1.53 s per lookup addition (43 × the paper's 35.9 ms). Our compiler therefore cannot yet say what a
  faithful schedule of the paper's operations costs to better than a factor of several.

The owner should decide which wording the project uses. This report's wording is: unsubstantiated by the
paper, not refuted by us.

## 6. Sensitivity to the machine

### 6.1 The paper's own model

From the paper's script with only the machine inputs changed (parameterized copy in
`compiler/_scratch/ge2021-gaps-20261002/papermodel`; it reproduces the printed table row at the defaults).

At the paper's design (d = 27, windows 5/5): **hours per run = 0.298 × reaction [µs] + 2.062 × cycle [µs]**.
At the defaults, 59% of the runtime is reaction-bound and 41% cycle-bound.

| Machine | Paper's design held fixed | | | Paper's optimizer re-run | | |
|---|---|---|---|---|---|---|
| cycle / reaction (µs) | hours per run | M qubits | retry risk | hours per run | M qubits | retry risk |
| 1 / 10 (paper) | 5.05 | 19.2 | 31% | 5.05 | 19.2 | 31% |
| 1.175 / 10 (our round) | 5.41 | 20.9 | 31% | 5.29 | 23.5 | 20% |
| 2 / 10 | 7.11 | 29.0 | 31% | 10.2 | 24.8 | 4% |
| 10 / 10 | 23.6 | 104.6 | 46% | 17.7 | 63.2 | 17% |
| 100 / 10 | 209 | 948 | 100% | 101 | 666 | 9% |
| 1 / 1 | 2.36 | 104.6 | 46% | 1.77 | 63.2 | 17% |
| 1 / 20 | 8.03 | 15.9 | 37% | 5.31 | 26.8 | 4% |
| 1 / 100 | 31.9 | 12.9 | 92% | 16.6 | 17.4 | 7% |
| 10 / 100 (both × 10) | 50.5 | 19.2 | 31% | 50.5 | 19.2 | 31% |

Gate error rate, optimizer re-run at 1 µs / 10 µs: 10⁻⁴ gives d = 13, 5.3 M qubits, 2.5 h; 5 × 10⁻⁴ gives
d = 21, 12.6 M, 4.6 h; 2 × 10⁻³ gives d = 41, 39.8 M, 9.0 h; 3 × 10⁻³ has no feasible point on the paper's
grid.

What this shows:
- The paper's qubit count depends on the ratio cycle ÷ reaction. The model buys
  ⌈depth · d · cycle ÷ (2 · reaction)⌉ factory pairs per piece (depth 5 at every point above) so that the
  adder always runs at one Toffoli per reaction time (`py:240-241`). A slower cycle at a fixed reaction
  time appears as more factories, not as a slower adder.
- The model never limits time by factory throughput, routing or decoders. Its sensitivity to every machine
  parameter other than cycle, reaction and gate error is zero.
- The lookup is timed at d/2 cycles per entry even where that is shorter than the reaction time.
- The paper does not sweep cycle or reaction time; both are constants in the script (`py:71-72`). Its one
  sentence on cycle time ("5× more optimistic will reduce the expected volume by a corresponding factor
  of 5", `tex:374`) holds only if the reaction time scales with it.

### 6.2 The compiled program

Each row is a full recompile of the same `.qec` with the installed options (the 14-option list plus
`adaptive-pitch,independent-trips`) on a changed machine, with the gadget contracts' capacities changed to
match, evaluated at the same inputs.

"Paper at this machine" maps the machine to the paper's two inputs with the paper's design held fixed:
cycle = our compiled round, reaction = `decoder_latency_ns`. The mapping is ours. The paper has no image
for the other fields. In particular, its magic-state time is 5 d cycles, while our `magic_state_latency_ns`
is an independent field. "Gap" is compiled ÷ paper-at-this-machine; the last column divides by the fixed
5.05 h.

| Point | Change from the baseline | Idle data kept alive at the listing's round? | Round | Compiled | vs baseline | Per lookup addition | Paper at this machine | Gap | Gap vs 5.05 h | Independent VM |
|---|---|---|---|---|---|---|---|---|---|---|
| route_1 | route 1 ns | OK | | refused: C6: qubit_routing_bandwidth load 3644000 at t=203320 exceeds the machine's 2834944 | | | | | | |
| route_10 | route 10 ns | OK | 1,085 ns | 36.26 d | +122.4% | 6.147 s | 5.22 h | 167 | 172 | admitted, bound equal; peak 14.40 M qubits |
| route_30 | route 30 ns | OK | 1,105 ns | 20.08 d | +23.1% | 3.387 s | 5.26 h | 92 | 95 | not run yet |
| **baseline** | none | OK | 1,175 ns | 16.30 d | +0.0% | 2.742 s | 5.41 h | 72 | 78 | admitted, bound equal; peak 16.10 M qubits |
| route_300 | route 300 ns | OK | 1,375 ns | 16.84 d | +3.3% | 2.828 s | 5.82 h | 69 | 80 | not run yet |
| route_1000 | route 1,000 ns | OK | 2,075 ns | 24.76 d | +51.9% | 4.159 s | 7.26 h | 82 | 118 | not run yet |
| route10_bw_x10 | routing bandwidth × 10; route 10 ns | OK | 1,085 ns | 15.12 d | -7.3% | 2.542 s | 5.22 h | 69 | 72 | not run yet |
| routebw_x0.25 | routing bandwidth × 0.25 | OK | 1,175 ns | 24.71 d | +51.5% | 4.175 s | 5.41 h | 110 | 118 | not run yet |
| routebw_x0.5 | routing bandwidth × 0.5 | OK | 1,175 ns | 18.35 d | +12.6% | 3.091 s | 5.41 h | 81 | 87 | not run yet |
| routebw_x2 | routing bandwidth × 2 | OK | 1,175 ns | 15.28 d | -6.3% | 2.567 s | 5.41 h | 68 | 73 | not run yet |
| routebw_x10 | routing bandwidth × 10 | OK | 1,175 ns | 14.26 d | -12.5% | 2.393 s | 5.41 h | 63 | 68 | not run yet |
| declat_1000 | decoder latency 1,000 ns | OK | 1,175 ns | 15.27 d | -6.4% | 2.568 s | 2.72 h | 135 | 73 | not run yet |
| declat_100000 | decoder latency 100,000 ns | OK | 1,175 ns | 27.17 d | +66.7% | 4.563 s | 32.26 h | 20 | 129 | not run yet |
| decbw_x0.5 | decoder bandwidth 364 | **NO**: decoders | 1,175 ns | 19.00 d (active schedule only) | +16.5% | 3.197 s | 5.41 h | n/a | n/a | not run yet |
| decbw_2000 | decoder bandwidth 2,000 | OK | 1,175 ns | 14.17 d | -13.1% | 2.382 s | 5.41 h | 63 | 67 | not run yet |
| decbw_x10 | decoder bandwidth 7,280 | OK | 1,175 ns | 14.05 d | -13.8% | 2.362 s | 5.41 h | 62 | 67 | not run yet |
| decoders_2000 | decoders 2,000 | **NO**: decoders | 1,175 ns | 16.54 d (active schedule only) | +1.4% | 2.782 s | 5.41 h | n/a | n/a | not run yet |
| magic_13500 | magic latency 13,500 ns | OK | 1,175 ns | 14.80 d | -9.2% | 2.493 s | 5.41 h | 66 | 70 | not run yet |
| magic_67500 | magic latency 67,500 ns | OK | 1,175 ns | 15.18 d | -6.9% | 2.555 s | 5.41 h | 67 | 72 | not run yet |
| magic_270000 | magic latency 270,000 ns | OK | 1,175 ns | 18.96 d | +16.3% | 3.183 s | 5.41 h | 84 | 90 | admitted, bound equal; peak 14.97 M qubits |
| factories_1 | factories 1 | OK | 1,175 ns | 23.67 d | +45.2% | 3.991 s | 5.41 h | 105 | 113 | not run yet |
| factories_14 | factories 14 | OK | 1,175 ns | 16.30 d | +0.0% | 2.742 s | 5.41 h | 72 | 78 | not run yet |
| gates_x0.5 | 1q gate 12 ns; 2q gate 25 ns; measure 275 ns; reset 125 ns | **NO**: decoders | 637 ns | 12.55 d (active schedule only) | -23.0% | 2.110 s | 4.30 h | n/a | n/a | not run yet |
| gates_x2 | 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns | OK | 2,250 ns | 23.88 d | +46.5% | 4.016 s | 7.62 h | 75 | 114 | not run yet |
| frame_10 | frame update 10 ns | OK | 1,175 ns | 15.56 d | -4.6% | 2.614 s | 5.41 h | 69 | 74 | not run yet |
| frame_400 | frame update 400 ns | OK | 1,175 ns | 25.30 d | +55.1% | 4.275 s | 5.41 h | 112 | 120 | not run yet |
| board_half | parallel gates × 0.5; classical bandwidth × 0.5; ancilla bandwidth × 0.5 | VM rule only: ancilla bandwidth, classical bandwidth, parallel gates | 1,175 ns | 16.30 d | +0.0% | 2.742 s | 5.41 h | 72 | 78 | not run yet |
| paper_literal | decoder bandwidth 7,280; classical bandwidth × 1.5; measure 375 ns | OK | 1,000 ns | 12.94 d | -20.6% | 2.175 s | 5.05 h | 62 | 62 | admitted, bound equal; peak 15.53 M qubits |
| joint_x2 | decoder bandwidth 364; 1q gate 50 ns; 2q gate 100 ns; measure 1,100 ns; reset 500 ns; route 200 ns; decoder latency 20,000 ns; magic latency 270,000 ns; frame update 80 ns | OK | 2,350 ns | 30.23 d | +85.4% | 5.078 s | 10.81 h | 67 | 144 | not run yet |
| optimistic | decoder bandwidth 7,280; routing bandwidth × 10; decoder latency 1,000 ns; magic latency 13,500 ns; frame update 10 ns | OK | 1,175 ns | 9.11 d | -44.1% | 1.530 s | 2.72 h | 80 | 43 | **refused**: GADGET_PROFILE_NOT_ADMITTED |
| pessimistic | decoder bandwidth 364; route 1,000 ns; decoder latency 100,000 ns; magic latency 270,000 ns | OK | 2,075 ns | 36.51 d | +123.9% | 6.126 s | 34.12 h | 26 | 174 | not run yet |
| all_caps_x0.1 | parallel gates × 0.1; decoders 1,424; classical bandwidth × 0.1; routing bandwidth × 0.1; ancilla bandwidth × 0.1 | **NO**: ancilla bandwidth, classical bandwidth, decoders, parallel gates | 1,175 ns | 39.19 d (active schedule only) | +140.4% | 6.643 s | 5.41 h | n/a | n/a | not run yet |
| ancbw_x0.02 | ancilla bandwidth × 0.02 | **NO**: ancilla bandwidth | 1,175 ns | 16.30 d (active schedule only) | +0.0% | 2.742 s | 5.41 h | n/a | n/a | not run yet |
| ancbw_x0.1 | ancilla bandwidth × 0.1 | **NO**: ancilla bandwidth | 1,175 ns | 16.30 d (active schedule only) | +0.0% | 2.742 s | 5.41 h | n/a | n/a | not run yet |
| ancbw_x0.5 | ancilla bandwidth × 0.5 | VM rule only: ancilla bandwidth | 1,175 ns | 16.30 d | +0.0% | 2.742 s | 5.41 h | 72 | 78 | not run yet |
| classbw_100GBps | classical bandwidth × 0.0386 | **NO**: classical bandwidth | 1,175 ns | 19.10 d (active schedule only) | +17.1% | 3.218 s | 5.41 h | n/a | n/a | not run yet |
| classbw_10GBps | classical bandwidth × 0.00386 | **NO**: classical bandwidth | | refused: one operation demands 174720 of classical_data_bandwidth, above the machine's 80000 | | | | | | |
| classbw_1GBps | classical bandwidth × 0.000386 | **NO**: classical bandwidth | | refused: one operation demands 174720 of classical_data_bandwidth, above the machine's 8000 | | | | | | |
| classbw_x0.02 | classical bandwidth × 0.02 | **NO**: classical bandwidth | 1,175 ns | 24.54 d (active schedule only) | +50.5% | 4.139 s | 5.41 h | n/a | n/a | not run yet |
| classbw_x0.1 | classical bandwidth × 0.1 | **NO**: classical bandwidth | 1,175 ns | 16.30 d (active schedule only) | +0.0% | 2.742 s | 5.41 h | n/a | n/a | not run yet |
| decoders_x0.02 | decoders 285 | **NO**: decoders | 1,175 ns | 25.36 d (active schedule only) | +55.5% | 4.279 s | 5.41 h | n/a | n/a | not run yet |
| decoders_x0.1 | decoders 1,424 | **NO**: decoders | 1,175 ns | 16.62 d (active schedule only) | +2.0% | 2.796 s | 5.41 h | n/a | n/a | not run yet |
| pargates_125000 | parallel gates × 0.0121 | **NO**: parallel gates | 1,175 ns | 23.67 d (active schedule only) | +45.2% | 3.992 s | 5.41 h | n/a | n/a | not run yet |
| pargates_500000 | parallel gates × 0.0482 | **NO**: parallel gates | 1,175 ns | 18.56 d (active schedule only) | +13.8% | 3.126 s | 5.41 h | n/a | n/a | not run yet |
| pargates_x0.001 | parallel gates × 0.001 | **NO**: parallel gates | | refused: one operation demands 87360 of max_parallel_gates, above the machine's 10365 | | | | | | |
| pargates_x0.02 | parallel gates × 0.02 | **NO**: parallel gates | 1,175 ns | 23.67 d (active schedule only) | +45.2% | 3.991 s | 5.41 h | n/a | n/a | not run yet |
| pargates_x0.1 | parallel gates × 0.1 | **NO**: parallel gates | 1,175 ns | 16.30 d (active schedule only) | +0.0% | 2.742 s | 5.41 h | n/a | n/a | not run yet |
| routebw_x0.1 | routing bandwidth × 0.1 | OK | 1,175 ns | 38.87 d | +138.4% | 6.589 s | 5.41 h | 173 | 185 | admitted, bound equal; peak 14.40 M qubits |

Not yet compiled: none.

**Which rows are run times.** The column "Idle data kept alive" is the static admission check
(`scripts/machine_admission/admission.py`): can the machine keep the program's 9,493 data blocks alive
(one syndrome round per block per round time) at the listing's own round, with the capacity that is
left? The compiler does not schedule idle maintenance, so it compiles machines that fail this check. For
those rows the compiled figure describes the active schedule of a machine that cannot run the program at
that round; the gap columns are left empty. 18 of the 47 machine points fail it. Most fail because a
capacity was cut below the idle board's own demand (parallel gates, decoders, classical or ancilla
bandwidth); `gates_x0.5` fails because a 637 ns round is faster than its 14,238 decoders can keep up with
(they keep up at 667 ns or slower). The verdicts are those of the same check on this sweep's listings
(`mem_admission/admission_v2.json`).

Eleven planned points were dropped to save time: decoder count × 0.5 and × 2, factories 56 and 112,
primitive times × 10, decoder bandwidth × 0.1, three single-capacity points now covered by one joint
point, and `qubits` 20 M and × 2. The `qubits` field is not enforced by the compile for this program
(section 7, U2), so a 20 M machine would change three printed lines of the listing and not the bound.
That statement is read from the compiler source and is not tested by the sweep.

Readings (the change against the sweep of the listing before the passes is given where the response
changed):
- **Reaction time.** The compiled program is nearly insensitive below 10 µs (−6.4% at 1 µs) and gains 67%
  at 100 µs. The paper's model is linear in it. The gap therefore falls from 135 to 20 as the control
  system slows (202 to 26 before the passes). The paper's headline is most exposed on fast-control
  machines, where its adder term vanishes and ours does not. In days the response barely changes: −1.04 d
  and +10.87 d now, −1.05 d and +10.97 d before.
- **Route latency** is non-monotone. A shorter route shortens each round slightly, but a route's bandwidth
  demand is qubits ÷ latency. At 100 ns at most 194 rounds can be routed at once; the member extraction's
  7 ns pitch (189 ns per member = 27 rounds × 7 ns, `L:21065-21066`) overlaps 168 of them; 7 ns is the
  smallest whole-nanosecond pitch within that limit (6 ns would overlap 196). At 10 ns at most 19. 100 ns is the minimum of the points tried: 30 ns gives +23%, 300 ns +3.3%. At
  10 ns the member extraction becomes the largest term (3.28 s per lookup addition) and the two adder
  pieces no longer fit together, so 10 ns costs +122% (+71% before the passes).
- **Magic-state latency** acts through the adder and the unary-iteration nodes (T16). The nodes move one
  for one with it; the adder chains become merge-bound at 67.5 µs and below, so the adder's gain saturates
  there; the nodes' gain does not. With the pieces in parallel only one chain waits, so 270 µs costs
  +16.3% (+18.1% before the passes) and 13.5 µs saves 0.249 s per lookup addition (0.356 s before).
- **Decoder bandwidth** × 10 saves 13.8% (9.6% before the passes): 0.380 s per lookup addition, in the
  nodes (0.188 s), the leaves (0.132 s) and the unlookup (0.060 s); the adder's pitches do not move (its fixed part
  saves 0.13 ms). By the decode rule it should saturate in steps: 1,966 bits/µs for one block's rounds,
  3,932 for two blocks, about 5,533 for a leaf's cat record. 2,000 bits/µs already gives −13.1%.
- **Factories.** 14 instead of 28 changes nothing, to the nanosecond. The schedule never uses them.
- **The +45.2% step is one magic state in flight** (+21.5% before the passes). One factory, 125,000 or
  207,305 parallel gates all give 23.67 d; 285 decoders give 25.36 d, with slower decodes on top. Each
  machine leaves room for only one AutoCCZ request at a time: a request holds 120,120 gates and 165
  decoders for 135 µs. The adder's MAJ and UMA trips can then no longer overlap: their pitch becomes the
  whole trip, 339.4 µs and 429.5 µs instead of 103.25 µs and 257.6 µs, and the two pieces add in sequence.
  The adder goes from 0.384 s to 1.633 s per lookup addition (the whole lookup addition: +1.249 s). One
  piece's chains keep their pitch with room for four requests (500,000 gates) and lose it with room for
  one (125,000). Running both pieces at once needs room for both contracts (8 factories, 989,120 gates).
  No point lies in between, so the least number of requests in flight is not measured.
- **The two pieces need room for both.** `independent-trips` runs them together only when both pieces'
  contracts fit the machine (per piece: 494,560 gates, 4 factories, 660 decoders, 990,080 bits/µs of
  classical bandwidth, 407,960 qubits/µs of routing). At 11 of the 47 points they add in sequence: one
  factory, route 10 ns, routing bandwidth × 0.25 and × 0.1, and seven points that fail the idle check
  (classical bandwidth 100 GB/s and × 0.02, parallel gates 125,000, 500,000 and × 0.02, decoders × 0.02,
  all capacities × 0.1). At 500,000 parallel gates the chains keep their pitch, but the pieces add in
  sequence: 18.56 d, the figure of `adaptive-pitch` alone (+0% before the passes). These points lose the
  T19 gain as well, which is part of why they move more than before.
- **Scaling every time by 2** (`joint_x2`) gives 1.85, not 2 (1.72 before the passes). The model is not
  homogeneous in time: the scheduler's pitches are integer nanoseconds, and capacities stated per
  microsecond do not scale.
- **Paper-literal machine** (measure 375 ns, so a 1,000 ns round; every block decoded within 10 µs):
  12.94 d, a gap of 62 (20.50 d and 98 before the passes).
- **Optimistic machine** (routing bandwidth × 10, magic 13.5 µs, decoder latency 1 µs, decoder bandwidth
  × 10, frame update 10 ns): 9.11 d, or 1.530 s per lookup addition, 43 × the paper's 5.05 h (16.08 d and
  2.718 s before the passes).

### 6.3 Which parameter moves which side

| Parameter | Paper's runtime | Compiled runtime (measured) | Gap |
|---|---|---|---|
| Reaction time (decoder latency) | linear, 59% share | −6.4% at × 0.1, +67% at × 10 (before the passes −4%, +46%) | 135 → 72 → 20 |
| Route latency | none beyond the round | +122% at 10 ns, +23% at 30 ns, +3.3% at 300 ns, +52% at 1,000 ns (before: +71% at 10 ns, +45% at 1,000 ns) | 69 to 167 |
| Routing bandwidth | none | −12.5% at × 10, +12.6% at × 0.5, +52% at × 0.25, +138% at × 0.1 (before: −8.5%, +8.6%, +26%, +82%) | 63 → 72 → 173 |
| Magic-state latency | none in time (it sets the factory count) | −9.2% at × 0.1, +16.3% at × 2 (before: −8.9%, +18.1%) | 66 to 84 |
| Decoder bandwidth | none | −13.1% at 2,000 bits/µs, −13.8% at × 10; × 0.5 cannot keep the idle data alive | 72 → 62 |
| Factory count | none in time | 0 at × 0.5, +45.2% at 1 factory (before: +21.5%) | 72 → 105 |
| Cycle time (all primitive times) | linear, 41% share | +46.5% at × 2 (before: +39%); × 0.5 outruns the decoders | 72 → 75 |
| Frame-update time | none | −4.6% at 10 ns, +55% at 400 ns (before: −3.1%, +38%; the same 9.0 d) | 69 → 112 |
| Decoder count, parallel gates, classical and ancilla bandwidth | none | none above the idle board's demand; below it the machine cannot run (section 6.2) | not a run time |
| Gate error rate / distance | sets d, then the cycle-bound terms | not a machine field: needs a recompile from `.qppm` at another distance | not swept |

### 6.4 What the paper's own design demands from the system

These figures follow from the paper's board, distance and cycle alone. They do not depend on our
compilation and would hold for a schedule exactly as the authors intend. The paper states none of them.

| System quantity | Value implied by the paper's design | How it is obtained |
|---|---|---|
| Syndrome data produced | 8.9 × 10⁶ bits/µs = **1.1 TB per second** on the script's board; 10.4 × 10⁶ bits/µs = 1.3 TB/s on the section-2 board | tiles × 728 stabilizer outcomes per tile per 1 µs cycle (12,276 or 14,238 tiles, d = 27) |
| Syndrome data per run | about 20 PB in the paper's 5.05 h | rate × 18,166 s on the script's board. At our 16.30 d it would be 1.6 EB on that board, 1.8 EB on the section-2 board our machine declares |
| Decoders running in real time | about 12,000 to 14,000 streams, each 91 MB/s, for the whole run | one stream per tile. A decoder slower than its stream builds an unbounded backlog |
| Decode inside the reaction time | a merge's window of 27 rounds is 19,656 bits per block. In 10 µs that is ten rounds of data: the reaction time is shorter than one code distance of rounds | `tex:1817-1818` defines reaction time to include "collect and error-correct" |
| Physical two-qubit gates | about 4 × 10⁷ per microsecond, 4 × 10¹³ per second | 2,808 CNOTs per tile per round in our compiled round |
| Readouts and resets | 10 million of each per microsecond | 728 per tile per cycle |
| Classical tables | 133 GB of table data, 2.2 Mbit delivered every 36 ms | 506,616 tables × 1,024 entries × 2,048 bits |
| Fix-up table on the critical path | 1,024 parities over 2,048 fresh outcomes, once per lookup addition, inside the 0.86 ms the paper gives the unlookup | `tex:595`; never discussed |
| Magic states | one CCZ per 10 µs per piece, 2.7 × 10⁹ in total, from 28 factories with a 3.6% supply margin and no rejection | `tex:799-800` |

Our machine file sets each capacity to exactly this idle demand (ledger 1079-1094): 10,365,264 parallel
gates, 14,238 decoders, 20,730,528 bits/µs as the VM charges readouts, 41,461,056 ancilla qubits/µs. Any
machine with less cannot keep its own data alive, whatever the algorithm does. That is a feasibility
threshold, not a slowdown.

What the sweep can and cannot say about these limits today:
- It measures slowdowns of the **active** schedule: the surgery, decoding and routing the program adds on
  top of the idle board. Those results are in section 6.2.
- The compile alone does not test the idle threshold: idle maintenance is a reservation that the VM
  charges, not part of the compiled schedule (section 7, U4). A compile on a machine with a tenth of the
  classical bandwidth can therefore succeed although the machine could not run. The static admission
  column and, for the points it has walked, the VM column of section 6.2 are the tests.
- The capacity-tightening points (decoders, classical bandwidth, parallel gates, ancilla bandwidth and
  routing bandwidth at × 0.1 and × 0.02) are in section 6.2. Above the idle demand the active schedule is
  insensitive to parallel gates, classical and ancilla bandwidth; below it the machine cannot run. The
  active schedule alone binds below about 1,000,000 gates in flight (the two adder pieces together hold
  989,120) and, slightly, below about 2,000 decoders (+1.4% at 2,000, +2.0% at 1,424; +55.5% at 285).

### 6.5 A sound floor: what a finite syndrome link does to the paper's own estimate

This bound needs no compilation and no schedule. Premises, all from the paper's design: every tile's
stabilizers are measured every cycle; the outcomes cross a link (or reach decoders) of total capacity
x times the board's stream of 1.1 TB/s; a CCZ factory takes 135 cycles; there are 28 factories; the run
needs 2.698 × 10⁹ CCZ states.

A machine that cannot carry the stream at 1 µs per cycle must stretch its cycle to 1/x µs. The factories
then deliver 28 states per 135/x µs, so

**T ≥ 2.698 × 10⁹ × 135 µs ÷ (28 · x) = 3.61 h ÷ x.**

| Syndrome link (or total decoder throughput) | x | Floor on the paper's run | ÷ 5.05 h |
|---|---|---|---|
| 1.1 TB/s (the implicit assumption) | 1 | 3.6 h (the paper's 5.05 h is above it) | 1 |
| 100 GB/s | 0.09 | 40 h | 8 |
| 10 GB/s | 0.009 | 17 d | 80 |
| 1 GB/s | 0.0009 | 168 d | 800 |

Cautions for anyone quoting these rows:
- The bound counts only magic-state supply. Idle rounds are not a fixed volume: on a slower cycle the
  reaction-bound adder idles for fewer rounds, so "total syndrome data ÷ bandwidth" is not a valid floor.
  An earlier draft of this section used it.
- "One link" is our reading of an aggregate capacity. With a decoder local to each tile the same number is
  the total of local wiring.
- A stretched cycle is charitable to the paper. Its error law is per round, so the bound assumes idle
  physical qubits do not decohere during a millisecond-long cycle. On real hardware the design would not
  run slower; it would not run.
- The gap grows as fast as one lowers the capacity. The finding is the unstated requirement and this
  curve; a single chosen point is not a finding.

Compiled at absolute classical bandwidths (the active schedule only; idle maintenance is not charged at
compile time, section 7 U4):

| Classical bandwidth | Result |
|---|---|
| 1 GB/s (8,000 bits/µs) | refused: "one operation demands 174720 of classical_data_bandwidth, above the machine's 8000". The operation is one magic-state factory request (120 tiles of syndrome data, 21.8 GB/s) |
| 10 GB/s | refused, same operation |
| 100 GB/s | compiles: 19.10 d, +17.1% over the baseline (+2.1% before the passes). The two adder pieces no longer fit together and add in sequence, and the MAJ pitch rises to 113.1 µs (+0.40 s per lookup addition); the cat measurement takes a classical-bandwidth stagger (+0.07 s) |

So on our model a single factory already needs more than 10 GB/s, and at 100 GB/s the active schedule loses
17%. But the 100 GB/s machine cannot run: its link is below the idle stream of our own 9,493 data blocks
(5.9 × 10⁶ bits/µs = 0.74 TB/s). The same holds for the sweep points with classical bandwidth × 0.1,
decoders × 0.1 and parallel gates × 0.1. Their compiled figures show only how the active schedule reacts.
The idle check is made for every point by the admission calculator (section 6.2).

### 6.6 Classical memory

**What is modelled today: nothing.** The machine has no storage field, the compiler has no storage
service, and the VM's `memory` is live physical qubits. Classical bits are charged only as a rate while
they move. A syndrome band that waits for a free decoder waits at no cost and without bound, so limited
decoder throughput appears only as later start times, never as backlog. An earlier scratch VM fork with a
`classical_memory` capacity exists (owner decisions of 2026-09-29, PBC lane); it was never installed and
never run on GE2021.

**What the run must store** (exact counts; the paper states none of them):

| Item | Paper's design | Our program |
|---|---|---|
| Lookup tables, if stored | 133 GB (505,965 tables × 1,024 entries × 2,048 bits) | 133 GB, and the same again for the unlookup's coefficient form |
| Lookup tables, if generated per lookup addition | one entry at a time; a classical computation the paper never mentions | same |
| Measurement records kept to the end | about 5 kbit (exponent readouts, final register) | 5,155 bits |
| Measurement records per lookup addition | a few kbit | 3,123 source records; the 1.58 × 10⁹ record slots are an address space, not a requirement |
| Syndrome buffer | 1.1 MB per buffered round on the 12,276-tile board; 30 MB for a window of d rounds (the window is our assumption) | 0.86 MB per round for 9,493 data blocks |
| Pauli frame | under 6 MB | under 6 MB |

**Reading.** Memory size is not where the paper's estimate breaks: tens of megabytes of working set plus
tables. Memory matters as the buffer between the syndrome stream and the decoders. If decoding capacity S
is below the stream A, no finite memory completes a feed-forward computation; the buffer overflows no
later than M ÷ (A − S), and the wait before each dependent step grows geometrically (Terhal 2015). So
classical memory is the quantity that turns "decoders too slow" from a later start time into a refusal.

**Installed 2026-10-02** (owner decision; not committed): optional machine fields `classical_memory`
(bits) and `decoder_window_rounds`, accepted and printed by the compilers and the Python readers; in the
OCaml VM, records are charged from write to last read, syndrome until its decode, a window buffer per
maintained block, and 2 bits of Pauli frame per live qubit, with refusal `CLASSICAL_MEMORY_NOT_ADMITTED`
naming the peak; and the static admission calculator `scripts/machine_admission/admission.py`. Machines
that declare nothing give byte-identical outputs (591 VM programs; the staged corpus). The two Lean
readers of the machine block are not yet updated. Static classical memory of our program is 26.8 MB
(window buffer, frame, retained records; tables generated), the same for the installed listing. Peak live
bits of the GE2021 listing's active schedule are unmeasured: the admitting VM runs declared no
`classical_memory` limit, so the VM did not report the figure.

### 6.7 The implied requirements against published hardware

Requirement ÷ best published figure. Sources and line-level citations are in
`compiler/_scratch/ge2021-gaps-20261002/limits/hardware_anchors.md`; the rows below are the ones its
checker confirmed.

| Quantity | Implied by the paper's design | Published | Ratio |
|---|---|---|---|
| Syndrome data rate | 1.1 to 1.3 TB/s | 21.8 Mbit/s decoded in real time (d = 5, Google 2024, arXiv 2408.13687) | 4 × 10⁵ |
| Real-time decoder streams with a quantum processor | 12,276 to 14,238 | 1 | 10⁴ |
| Physical two-qubit gates per second | 4 × 10¹³ | 1.5 × 10⁸ (d = 7 memory, same experiment) | 2 × 10⁵ |
| Two-qubit gates in flight | 9 to 10 million | about 50 | 2 × 10⁵ |
| Surface-code cycle | 1 µs | 0.9 to 1.7 µs | about 1 |
| Physical feedback latency without decoding | inside the 10 µs | 0.35 to 2.9 µs | fits |
| Decode inside the reaction time | 27 rounds of a d = 27 block in 10 µs | 63 µs decoder latency at d = 5 (Google 2024); 9.6 µs full response on an 8-qubit experiment (Riverlane and Rigetti 2024, arXiv 2410.05202) | not met at any comparable size |

Per unit, the paper's assumptions are near published figures: the cycle time is demonstrated and one
decoder per tile agrees with later design estimates. The capacities it leaves out scale with the machine
and sit four to five orders of magnitude beyond anything operated. The reaction time is the anchored weak
point. Later Shor estimates read for this table either repeat the 10 µs assumption or assume classical
overhead away.

With the paper's optimizer re-run at reaction times of 49 to 71 µs (a published window-decoding model on
published decoder timings; one model, an unfabricated ASIC design), its own estimate becomes 9.8 to 12.8 h
per run instead of 5.05 h.

### 6.8 The scheduler passes (installed 2026-10-04)

Two of the compiler causes of section 5 (T15, T19) now have general, opt-in scheduler passes. formalrv-71
wrote them as a scratch prototype, checked twice by skeptics
(`compiler/_scratch/ge2021-gaps-20261002/tighten/proto`, `CHECK_T15.md` and `CHECK_T19.md`), then rebased it
with a third check (`tighten/proto_v2`, `README.md` and `CHECK.md`); the scheduler's owner, formalrv-45, reviewed and committed them as e3dda447.
With the options off every output is byte-identical. On 2026-10-04 the owner switched the GE2021 audit
figure to a compile with both; the installed listing of section 2 is that compile.

| Options added to the 14-option list | GE2021 per run | One lookup addition | Gap vs 5.05 h |
|---|---|---|---|
| none (the listing before, installed until 2026-10-04) | 23.94 d | 4.044 s | 114 |
| `independent-trips` | 21.70 d | 3.661 s | 103 |
| `adaptive-pitch` | 18.56 d | 3.126 s | 88 |
| both (**the installed listing**) | **16.30 d** | **2.742 s** | **78** |

The two one-option rows are the prototype's compiles (`tighten/proto/README.md`); the `independent-trips`
row was reproduced on the rebased build, the `adaptive-pitch` row was not.

- `adaptive-pitch` (T15): a pipelined loop whose trips provably never conflict runs them all at once when
  the machine has capacity for all of them (`every 0 ns`), else at the pitch it had. It removes the leaf's
  widest-layer charge and the search-cap staggers: the leaf goes from 1.959 ms to 1.063 ms, 0.917 s per
  lookup addition.
- `independent-trips` (T19): a loop whose body is one call runs its trips concurrently when the compiler
  proves the trips' cells disjoint and they fit the machine together. The two runway pieces now add in
  parallel, as the paper describes: the adder goes from 0.765 s to 0.384 s per lookup addition. Its
  capacity test reads the callees' contracts. Those are true bounds since F33 (barrier callee contracts, a
  finding of this work), which now runs in every compile. Where two pieces do not fit, they add in
  sequence (11 of the 47 sweep points, section 6.2).
- Checks before the commit: every compiler checker accepts the GE2021 compile; with the options off,
  GE2021 and 480 further compiles are byte-identical; 199 and 337 span mutants on the changed units are
  all refused; four adversarial runway programs fall back to serial. With `FORMALRV_VM_ACTUAL_SERVICES=1`,
  the OCaml VM admits the extracted runway program with the pieces in parallel (384,211,640 ns, peak at
  most 16,096,437 qubits against at most 14,963,869 in sequence); in its default mode it refuses the
  program both ways (`GADGET_PROFILE_NOT_ADMITTED`, the known `relocMajChain` bound).
- Trip order. The cross-trip dependence check (F32, extended by F34 to F36 in e033b40f) compares pairs of
  trips of one loop at the listing level: a definite conflict refuses, and a pair it cannot prove apart is
  listed as `C6 trips unverified`. On the installed listing: 297,805 pairs proved in order, 0 not proved,
  25 loops not compared, and 2,488 trip pairs unverified, in 23 loops of 6 units (`geCopyFoldedWindow`
  1,389 pairs in 5 loops, `unaryQROMSegCoh` 782 in 11, `gIdealIQFTRead` 258 in 3, `powerProductRelease`
  54 in 1, `cPrepMasked` 4 in 2, `ge2021UnlookPhaseup` 1 in 1; the compiler's summary line calls them
  "overlapping loops"). For those pairs the only evidence that the overlap is sound is the scheduler's own
  proof. Among them are the leaf loops whose periods `adaptive-pitch` set to 0 at the point (`rv_cat182`,
  `L:20992`; `rv_fan177`, `L:21023`), so T15's 0.917 s rests on that pass's own proof, which prints no
  side condition. `gRunwayAdd`'s loop is not in this list; `independent-trips` prints its proof as a side
  condition (section 2).

The remaining compiler-side items of section 5 are the magic state requested inside its step (T16, 0.249 s
measured; it needs new explicit syntax), the serial frame updates (T20, 0.168 s) and the worst-case slots
(T18, about 0.05 s), besides the admitted recursion limitation (T17).

## 7. What is not established about our own figure

| # | Item | Why it matters |
|---|---|---|
| U1 | **VM admission holds in one mode and for the points walked.** The installed listing is `RESOURCE_VALIDATED` by the independent VM (1679a493) with `FORMALRV_VM_ACTUAL_SERVICES=1`; the VM's runtime bound equals the compiler's 1,408,696,391,683,647 ns. In its default mode (declared contracts charged) the VM refuses at `relocMajChain`'s contract envelope. The VM has no route-before-gate rule. Sweep points are admitted one by one (section 6.2, last column). The listing before the scheduler passes was never admitted | the runtime and the service peaks of the installed schedule are confirmed by a second implementation; the declared contracts are not, and a point marked "not run yet" rests on the compiler's checks, where 2,488 trip pairs (in 23 loops) are unverified by the trip check |
| U2 | **61 of the 66 gadget contracts in the installed listing are authored placeholders** (10¹² qubits, 10¹⁸ ns, every service equal to the machine; input `gadgets.sysspec`), and all specs sit in the folder's header file, not beside their gadgets. Owner decision 2026-10-05: every gadget carries a compiler-generated, tight contract in its own `<gadget>.spec.sysprog`, the machine is a separate input file, each sensitivity point has its own folder, and the VM checks the printed contracts in default mode. In work. **Peak qubits are known from the VM only.** The VM's upper bound for the installed listing is 16,096,437 qubits of 22,325,184 (data register 6,920,397). The compiler does not check it: 61 gadget contracts and the program contract declare 10¹² qubits and 10¹⁸ ns, the `.qec` has no `witness` line, and the log's "within … the live-ancilla budget" is vacuous here | a smaller board can be tested only by a VM run (hours), not at compile time; the declared qubit contracts carry no information |
| U3 | **Active rounds are routed in the installed listing; the owner decided on 2026-10-04 that rounds inside a patch are not.** The installed listing charges each active round 100 ns and 14,570 qubits/µs of routing; idle maintenance declares none (and the VM now refuses a maintenance contract whose routing field it cannot charge). The opt-in pass `local-rounds` implements the decision for codes whose block is one planar patch: a round is 1,075 ns and the program 13.60 d. That figure is compiler-checked only: the pass is in review and its listing has not been walked by the VM | the installed 16.30 d is the pessimistic side of this choice; the route-latency and routing-bandwidth rows of section 6.2 will move when the pass is installed |
| U4 | **Maintenance is a reservation, not a schedule** (`idle_extracts: 0`, `--maintenance background`). C6 does not deduct it from the capacities, and the two scheduler passes size their overlap against the same capacities | the VM adds the reservation to every service when it walks a listing; the peaks it reports for the installed listing (status block) include it. For a point the VM has not walked, the peaks are unconfirmed |
| U5 | **Flat routing.** Every route takes 100 ns whatever its size or distance | distance and congestion are not modelled |
| U6 | **Distillation failure is not modelled**: a magic request always succeeds after 135 µs. On the supply side this is the paper's omission too (T9). Unlike the paper, our figure has no retry term (E9) | |
| U7 | **No Lean theorem covers the listing's timing.** The two passes are committed (e3dda447), but the staged compiler's working tree carries other sessions' uncommitted changes, and HEAD alone does not build (section 2) | the `.qec → .sysprog` step rests on the compiler's own checks; the Lean re-check of the new passes' prover certificates has not been run |
| U8 | **Printed `.qppm` resource rows are not exact** (`magicT` over- and undercounts; the top row ends `bound: unknown`) | quote the `.prog` row (2,714,641,288 Toffolis) or the `N_T` function |

U3 was decided by the owner on 2026-10-04 (rounds inside a patch are unrouted; only gates between
patches are routed). The older R2 chain, which left two-qubit gates unrouted, reached 17.54 d on this
machine.

## 8. Corrections to earlier reports

Not exhaustive.

| Earlier statement | Correction |
|---|---|
| This report, version of 2026-10-02: 23.94 d per run, ratio 114, 4.044 s per lookup addition | that is the listing before the scheduler passes. The installed listing gives 16.30 d, ratio 78, 2.742 s (section 6.8) |
| Attribution report: 110× per lookup addition, of which 88× the paper's | Against 35.9 ms the ratio was 112.6 per lookup addition and 114 per run for the listing it described; for the installed listing 76.4 and 78. The split is in section 5 |
| Attribution report and consolidation note: 23.94 d is "admissible" | the VM never admitted that listing. The installed one is admitted, in measured-services mode (U1) |
| Attribution report: "4.08 s per lookup addition" | 4.044 s was the lookup-addition gadget; 4.08 s is the program ÷ 506,616 and includes the QFT and preparation |
| Attribution report, "leaves' fan-out merges 0.68 + 0.05 + 0.24 s" | the 0.24 s is not the fan-out CNOTs: it is the merge's frame updates (0.168 s), its cat measurement stagger (0.057 s) and its decode stagger (0.010 s) |
| Attribution report, "member extraction 0.57 s, bound by routing bandwidth", "168 concurrent rounds" | 0.40 s is routing-bound; 0.17 s was the 3 ns fan-out stagger from the scheduler's search cap, now removed (T15). The capacity limit is 194 rounds; 168 is what the 7 ns pitch overlaps |
| Attribution report, checker's cat-layer charge 0.62 s (net) as the only compiler term | charged artifacts totalled 0.92 s (gross; the cat-layer part 0.68 s gross); `adaptive-pitch` removed 0.917 s |
| Attribution report, "magic wait … MAJ pitch 102.5 µs" as merges on the carry path | both chain pitches are pinned to the magic-state arrival (T16) |
| Attribution report, "everything else about 0.1 s: phase-up, the window copy, readouts" | 0.087 s is the unlookup's power products; readouts are not inside a lookup addition |
| Attribution report, routed round "about 1.06×" | 1.175 on cycle-bound terms, 1.07 on the floor |
| Attribution report, "attribution 100%" | the table covers the lookup addition only; the QFT (4.56 h) and the preparation (0.89 h) were unclassified |
| Attribution report, lower-bound reaction "10.1 µs" | the compiler charges a small record exactly 10,000 ns |
| Attribution report, source "staged and not yet installed" | the installed `GE2021.qppm` gives the installed `GE2021.qec`, and the installed listing is compiled from it (section 2) |
| Consolidation note: "IQFT alone 3.58 h" | 4.56 h in the installed listing; no record explains the difference |
| Ledger: "about 15 expected failures per run" | that used the old 1.138 × 10¹⁵ ns R2 measurement and another cell count; 12 to 13 at the installed bound (E1) |
| `Semantic/Compilation/README.md` success row `1/16 − E − L` | superseded by the recoverable bound (E3) |

## 9. Reproducing

Inputs are in [`../Inputs/RuntimeGap`](../Inputs/RuntimeGap). Binaries from `compiler/_build/default/bin`,
built from the working-tree snapshot of section 2 (`v2/wt/compiler`), run from `compiler/`. The installed
listing was made with `compiler/_scratch/ge2021-gaps-20261002/v2/qec_sys_staged.exe`, built from the
snapshot of section 2; `compiler/_build/default/bin` reproduces it only if built from a tree containing
e3dda447.

1. `.qec`: `prepare_qec ../FormalRV/Audit/GidneyEkera2021/GE2021.qppm --code surface --distance 27 --requires
   --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz
   --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh
   --opt pipeline-carry --opt autoccz -o OUT.qec` (2 seconds). The result is the installed `GE2021.qec`
   (f5e28e89).
2. Listing: `qec_sys_staged OUT.qec --machine paper_route100.machine --system-spec gadgets.sysspec
   -o OUT.sysprog --maintenance background --point execution.inputs --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips`
   (about 16 minutes, about 4 GB). From the repository root,
   `python scripts/regenerate_paper_listings.py --papers GE2021` runs the same compile on the installed
   inputs; its GE2021 entry adds `adaptive-pitch,independent-trips` to the 14 options.
3. Bound: `python ../Tools/sysprog_span.py OUT.sysprog execution.inputs` (5 to 12 minutes, 2 to 3 GB).
   Terms of one lookup addition: `python compiler/_scratch/ge2021-gaps-20261002/limits/fast_span.py OUT.sysprog
   execution.inputs --terms gLaRwAtLoaded qecParam46=5 qecParam47=2048` (seconds).
4. Sweep: `compiler/_scratch/ge2021-gaps-20261002/sweep.py points_v2.json JOBS` with `SWEEP_DIR=sweep_v2`,
   `SWEEP_EXE=v2/qec_sys_staged.exe`, `SWEEP_QEC=base.qec` (the installed `GE2021.qec`, md5
   `66d44d9c50be69cc642c9e1d16c0901e`) and `SWEEP_EXTRA_OPTS=,adaptive-pitch,independent-trips`, all set by
   `run_sweep_v2.ps1`, rewrites the machine line, the factory latencies and the contracts' capacities for
   each point. The script's defaults are the older binary and baseline. `make_tables.py` with
   `TABLE_SWEEP=sweep_v2 TABLE_BASE_NS=1408696391683647 TABLE_ADMISSION=admission_v2.json` prints the
   table of section 6.2; `mem_admission/admission_v2.json` holds the idle verdicts. The per-point numbers are in
   [`GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json`](GAP_AND_SENSITIVITY_SWEEP_2026_10_02.json). The sweep of
   the listing before the passes is in `compiler/_scratch/ge2021-gaps-20261002/sweep`.
5. Paper model: `compiler/_scratch/ge2021-gaps-20261002/papermodel/run_paper_model_sweep.py`.
6. Independent VM: `ftq_vm/ocaml/resource_vm.ml` at 1679a493, built as `resource_vm.exe`; for one listing
   `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 resource_vm.exe OUT.sysprog --json
   --validate-resources --inputs execution.inputs` (1.2 to 2.3 hours, 4.5 GB). The machine is the listing's
   own machine line. `compiler/_scratch/ge2021-gaps-20261002/vm_sweep.py` runs it over the sweep listings,
   one at a time, into `vm_sweep_v2/<point>.json`; `make_tables.py` reads those for the last column.

The readers' notes behind sections 3 to 7, with line-level citations, and the checkers' findings on the
first draft are in `compiler/_scratch/ge2021-gaps-20261002/notes` and `verify_findings.txt`. The scheduler
passes' prototype, its checks and the before/after terms are in
`compiler/_scratch/ge2021-gaps-20261002/tighten`.
