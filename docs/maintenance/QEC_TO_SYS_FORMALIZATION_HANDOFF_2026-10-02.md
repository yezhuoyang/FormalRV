# Handoff: formalize the `.qec` → `.sysprog` compilation (2026-10-02)

Paste everything below the line into a fresh session started in `C:\Users\yezhu\Documents\FormalRV`.

---

You are picking up one goal in the FormalRV repository: **formalize the compilation from `.qec`
(QParamQEC) to `.sysprog` (QParamSys)**, and complete it. The owner has decided the items below must be
finished. Ask only when an item needs a design decision that is theirs.

## The goal, in the owner's words

"The goal is to prove no bug exists (that will make the resource auditing wrong), so you should try
to find bugs throughout the process."

A resource audit reports a runtime and a qubit count read from a `.sysprog`. Those numbers are wrong
if the listing:
- omits work the `.qec` program requires;
- sizes a span or a register by a formula that is too small at some parameter point;
- breaks a machine constraint that a checker fails to notice.

Done means a machine-checked statement that none of these happens, for every parameter point meeting
the program's `requires`, for the three paper programs.

## What "done" looks like

1. **One compiler.** `compiler/_build/default/bin/qec_sys_staged.exe` (the staged chain P1–P7 in
   `compiler/lib/qec_to_sys/sysc_*.ml`) produces every `.sysprog`. R2 (`rules2.ml`, `qec_sys.exe`) is retired for
   the paper artifacts.
2. **Each pass formalized.** In Lean each pass has a judgement, a checker function, a
   `checker = true → judgement` theorem and a soundness lemma. The chain composes to the theorem of
   item 3.
3. **Resource soundness, for every parameter point.** For a listing `L` compiled from a program `Q`
   on machine `M`, and every valuation `ρ` meeting `Q`'s `requires`:
   - *completeness of work:* each execution of `L` at `ρ` contains, for every statement `Q` executes
     at `ρ`, that statement's template operations (rounds, merges, decodes, magic requests);
   - *validity:* the execution respects every capacity of `M` at every instant, the route, request
     and release discipline, qubit exclusivity and causality;
   - *bounds:* `L`'s declared spans and register widths bound the execution's.

   The scope is resources. Quantum-state correctness of the templates is C2's stabilizer check plus
   `Ladder.lean`. Noise is out of scope.
4. **Each artifact validated.** For GE2021, Gidney2025 and CainXu2026, with only `propext`,
   `Quot.sound`, `Classical.choice`:
   - the installed `.sysprog` is the chain's output on the installed `.qec`;
   - the item-3 theorem is instantiated for it;
   - its reported runtime and qubits are the theorem's bounds at the paper point.
5. **Reproducible.** `python scripts/check_staged_corpus.py` passes every example on both VMs, and
   one command regenerates the three paper listings.

## Where it stands (verified 2026-10-02)

Read `docs/design/QEC_TO_SYS_PASSES.md` first: the pass chain, the rules, §4.6a–§4.6e (optional
passes), §7 (status and findings F1–F14) and §8 (milestones).

- **Installed artifacts.**
  - `FormalRV/Audit/CainXu2026/CainXu2026Kernel.sysprog/` is **R2 output**, not the staged chain's.
  - GE2021 and Gidney2025 have **no installed `.sysprog`**.
- **OCaml chain.** P1–P7 work for the core fragment. Checkers C2 (templates), C4 (system calls) and
  C6 capacity run on every compile, and a failing check refuses the compile.
  - The sources are **uncommitted**: they depend on other sessions' uncommitted shared modules.
  - Corpus: 65 of 66 examples pass both VMs. The exception is `GE2021Const/cPrepConst`, which the
    OCaml VM refuses because of its footprint hull.
- **GE2021.** 2,068,287,318,102,587 ns (23.94 d) at the A.2 point. It is certified by the OCaml
  checkers C2/C4/C6 and **not admitted by the VM** (two refusals from VM abstractions, §4.6c). Its
  `.qec` comes from a scratch `.qppm` (`compiler/_scratch/onezone_parity/out/60_GE2021.qppm`).
- **Lean.** `FormalRV/Compile/SysPasses/` has six modules with no `sorry`: `Syscall`, `Reorder`,
  `SyscallOrder`, `Layout`, `Capacity`, `Ladder`. They prove the checkers' judgements sound. The C4
  export is re-checked in the kernel for three small examples.
- **What is trusted and should not be:**
  - the OCaml checkers themselves, C4's export excepted;
  - `Sysc_lin`'s prover (facts, quotients, a Farkas simplex);
  - span and width formulas away from the witness;
  - the VMs, which check qubit exclusivity, route validity and causality **at the witness point only**.

## What the first bug hunt found (2026-10-02)

- **Witness sweep** (`scripts/sweep_staged_witness.py`): 199 points beyond the witnesses. One bug,
  F15: a leftover decode job's slot was reserved when the job was absent. It was an over-count, and
  it is fixed.
- **Census** (`scripts/census_staged_vs_r2.py`): the staged and R2 listings execute the same
  measurements, decodes, decoded bits, magic requests and frames on 60 examples and 88 swept points,
  and each decodes every syndrome bit exactly once.
- **Mutation controls**: eleven planted faults. They show what no checker sees today (F16–F18 in the
  design doc): gate content of the final listing, work the `.qec` demands, and, for listings too
  large for the Python VM, the record discipline.

These three gaps set the order below: a checker on the **emitted listing** for each, then its proof.

## Progress since this handoff was written (2026-10-02, afternoon)

Item 0 is done. Design doc §4.7 describes the three checkers; §7 has findings F19-F23.

- **L1, L2, L3** (`compiler/lib/qec_to_sys/sysc_listing.ml`, prover `compiler/lib/qec_to_sys/sysc_prove.ml`) run on every
  compile after P7 and refuse it on failure.
  - L1: gate content and lifetime, exclusivity and route discipline of every compiler helper.
  - L2: per unit, the listing's rounds, decoded bits, magic requests and calls are at least the
    `.qec`'s demand, proved for every valuation.
  - L3: every decode band is matched bit for bit with writes that finish before it starts, and no
    syndrome write is left undecoded.
- **Results.** Corpus: 66 of 66 under every optional pass (explicit and no maintenance). GE2021 at
  the paper machine: accepted by all three (706 decode bands, 5,474 order obligations).
  No compiler fault found. One finding about the program: F23, a family extraction decodes the
  slots of members its mask excludes (an over-count, not yet measured).
- **Controls.** `compiler/test/sysc_listing_mutants.ml`: every planted fault of the kinds the
  checkers claim is refused, except the decode of a cat band (F21). `--gaps` shows what is not
  claimed yet: gates, routes, requests and frame updates of authored units (F20).
- **Lean.** `FormalRV/Compile/SysPasses/Records.lean`: L3's chain judgement, its checker and its
  soundness at one parameter point.
- **Tools.** `SYSC_DUMP_LISTING=path`, `compiler/test/sysc_listing_replay`, `sysc_listing_mutants
  --dump`: a paper listing is re-checked in seconds.

Later the same day (design doc §4.8, findings F24-F26; local commits e5f5d31b, 23fe3052, 40f5ceb9):

- **K4, K5, K6** (`compiler/lib/qec_to_sys/sysc_keep.ml`): P4, P5 and P6 keep each unit's operations, for
  every parameter point. With C2 on the VPC this carries gate content to the listing: F20 and F21
  are closed, and the mutation controls refuse every planted fault, including the former `--gaps`
  probes. GE2021: all 67 units pass.
- **C2 on emitted family merges**: the family and cat loops P2 emits are simulated at sizes 1-3 and
  every mask pattern (GE2021: 13 instances).
- **C5** (`Sysc_keep.c5`): ancilla allocations never overlap; fully proved on the corpus; open:
  GE2021 25, Gidney2025 15, one CainXu gadget 1 (F25). Reported, not refused yet.
- **A compiler fault found and fixed (F26)**: group renaming in `peel-first` left call arguments on
  the old group; C4 refused Gidney2025. Also fixed: a stack overflow on CainXu's encoder.
- **Lean**: `SysPasses/Keep.lean` (`keeps_ops`), `Records.batches_chained`.
- Shared work: formalrv-8e runs CainXu2026 through these checks and extended `Sysc_prove` (linear
  sums); formalrv-71 is installing an optional `classical_memory` machine limit into `sysc.ml`
  (the listing-side check of its rule is to be added on L3); formalrv-0e's cold storage will need
  phase-aware L1/L2.

Evening of the same day (design doc §4.8; local commit 157a7df4 and the one before it):

- **C6 dependences** (`Sysc_keep.c6_order`): operations on a common qubit or record keep program
  order in time. GE2021: 213,982 orderings proved, none violated.
- **C6 spans** (`Sysc_keep.c6_spans`, item 3 for time): every declared span bounds its unit's
  execution, for every valuation.
  - Covered: loops, loops whose trip count moves with an outer index, trip clocks (by the listing
    tables) and dispatch arms.
  - A self-recursive unit is checked by induction from a closed form read off its self call. Every
    caller passes that form, the rank decreases, and the body fits.
  - GE2021: 34,014 ends proved, 0 open, every scope compared (the IQFT's nested trip clocks
    included). Corpus in three configurations: all proved.
  - Mutation controls refuse all 336 span faults planted. A scope left uncompared counts as an
    escape.
- Both run from the replay and mutation tools. The compile runs them once `sysc.ml` is free
  (formalrv-71 holds it).
- **Lean**: `SysPasses/Spans.lean` (`ends_le_bound`, `within_span`) and `SysPasses/Order.lean`
  (`check_sound`, `start_le_of_check`: the dependence walk gives `Reorder.run_time_order`'s
  hypothesis).
- **No compiler fault** found by either check. The one hole was in the check itself: a one-trip
  loop with a moving period was left uncompared. Found by the controls and fixed.
- **Gidney2025** does not finish a compile within two hours. P6 is the bottleneck: `clean` in the
  call footprints takes minutes per loop unit, and one unit (`gUnloop3Rounds`) takes over an hour.
  `SYSC_PROFILE=1` now prints P6 time per category for each unit.
  A memo of `clean` keyed by the fact generation (`SYSC_CLEAN_MEMO=1`) cuts the heavy units about
  4x (gLoop3 454 to 115 s). It is byte-identical on the corpus; the GE2021 comparison is running.

Late evening (local commits f6c1ec56, 220bc309, dc302bb7, 57345d80; design doc F27-F29):

- **C6 dependences and C6 spans run in every compile.** A violation or an unproved span refuses it.
- **F27, a gap in L2.** Work moved under a guard was invisible. The census is now kept by guard
  depth; Lean `SysPasses/Census.lean`.
- **F28, a soundness fault in the span check itself.** A clocked loop's base was missing. Fixed;
  GE2021 re-proved.
- **Gidney2025 compiles end to end with every checker for the first time** (1,533 s).
  - The P6 memo of `clean` and `split` is byte-identical on GE2021 and the corpus.
  - The false alarms it exposed were checker limits, fixed generally (F29). No listing fault.
- **CainXu2026.**
  - The `qclaInitG` repro passes every listing check: 2,286,881 span ends.
  - `qec_sys_staged` links with a 2 GiB stack (the LP24 encoder overflowed 32 MB).
- **One command:** `python scripts/regenerate_paper_listings.py` regenerates the three listings
  into an output directory (it installs nothing).
- **Lean:** `Order.lean` (dependence walk ⇒ `Reorder.run_time_order`'s hypothesis), `Census.lean`
  and `Spans.lean`, all with standard axioms.

Night (local commits 6ff7a83e, e69456c5, 96220e35, e1922925, 7ef09df7, 73382dd2):

- **Prover.** It splits a context subtraction (with the subtraction's value) when the goal has
  nothing left to split. Value facts are added only for context splits; adding them on every
  split had cost a C5 item through the capped product pool. Monus bounds `a -. b <= a`.
- **C5.** A presence-bounded attempt closes CainXu `qclaInitG` (0 open). GE2021 25, Gidney2025 17.
- **C6 dependences.** Loops of calls are now compared through the callees' footprints: GE2021
  480,454 orderings (was 213,982), 48 not compared (was 225); Gidney2025 613,941, 39 (was 533).
- **Lean.**
  - `Allocation.lean` (`bands_disjoint`, C5's judgement).
  - `Certificate.lean` (`checkTree_sound`: case splits plus Farkas leaves, re-checked by `decide`).
  - The exporter from `Sysc_prove` is the open half of item 5.
- **Incident.** The sysc.ml committed in dc302bb7 did not parse: a zero-context partial stage
  misplaced lines. Fixed in e69456c5. Partial stages are now built from the working file and
  checked to parse before committing.

Late night (32d3def4, 7ef09df7, 73382dd2, 5483d6a4):

- **C6 dependences, wider coverage.**
  - Loops of calls are compared through the callees' footprints.
  - An if/else that P6 merged into one dispatch is now paired arm by arm. Before, the bodies of
    those branches (8 units on the two papers) were not checked at all.
  - GE2021: 553,645 orderings proved, 68 not compared, 0 violated. Gidney2025: 620,882, 34, 0.
  - `SYSC_C6_TRACE=1` says why each pair is not compared.
- **Item 5 next step.** The exporter for `Certificate.lean`. Suggested design:
  - a Lean mirror of `Gexpr` with a verified translation to polynomials;
  - Lean derives the atoms' value facts at each split itself;
  - leaves carry polynomial multipliers for those equalities;
  - the OCaml side then exports only goals, split choices and multipliers.

What this changes in the list below:

- Item 1: the mutation controls now exist per checker. Prover controls are still to do, and now
  cover `Sysc_prove` as well as `Sysc_lin`.
- New item, before item 2: **gate content of authored units (F20).** Either the merge check on the
  listing, or a per-pass check that P4-P7 keep each unit's operations.
- Item 2 (C5) also owes L3 two facts: records are written once, and decode bands are disjoint.
- Items 2-5: the Lean side now also owes soundness for L1, L2 and the prover's certificates
  (a case tree with a Farkas combination at each leaf is the natural export).
- Item 6: run L1-L3 on Gidney2025 and CainXu2026 before installing their listings.
- formalrv-0e's cold storage adds phased round helpers; L1 and L2 must become phase-aware when it
  merges (the demand stays computed from the `.qec` and the code only).

## Progress on 2026-10-03 (formalrv-45; commits 3f2cc949 .. ae537744, local)

Completion about 71%; about 4 working days left (weights in the session report).

- **Installed.** `GE2021.sysprog/` (by formalrv-71) is byte-identical to the staged compile. `Gidney2025.sysprog/` was installed with the owner's approval; the VM refuses it on qubit capacity until cold storage (F31).
- **CainXu2026.** The C6 span refusal is closed (F30 and the template rule). C5 has 61 open items (was 239) and takes 126 s on a P1–P5 dump (was 6,947 s in the compile). K6+C6 on the lookup takes 901 s (was 9,698 s). Spans on the slow units are 4–35x faster. The final compile, with GE2021's options and `--point`, is formalrv-8e's to run.
- **Findings.** F30 (false alarm, cxIQFTRead spans); F31 (data register never compared with the machine's qubits for a symbolic width; now a `C6 qubits` line and `--point`).
- **Prover.** Every simplex yes is re-checked with integers and exported (`SYSC_CERT_OUT`); `scripts/check_prover_certificates.py` has the kernel check them (GE2021 729, Gidney2025 1,261 leaves). `ProverFacts.lean` proves the fact families. Not yet: the case-split trees and fact provenance.
- **Lean.** `Monotone`, `ProverFacts`, `Chain` (`resource_sound`, a listing-unit model with the kinds and span links proved: `unit_resource_sound`). Not yet: the dependence and band links, trip-dependent addresses, and reading a `.sysprog` unit as a `Unit`.
- **Tools.** Replay selectors (`SYSC_REPLAY_K6/_SPANS/_L1/_L2/_L3/_C5`), C5 dump (`SYSC_C5_DUMP`), paper-point search (`SYSC_C5_SEARCH`), statistics and heartbeat (`SYSC_C5_STATS`, `SYSC_C6_STATS`).
- **Open C5 items, searched at the paper points with no violation.** GE2021 23, Gidney2025 2, CainXu2026 61.

## Progress on 2026-10-04 (formalrv-45; commits 15ed717f .. a8c23b13, local)

Completion about 84%; about 2 working days left.

- **Cross-trip dependences (C6 trips).** F32 added the check. F34–F36 then found and fixed three holes in it: a later trip was read at the wrong index; an index was hidden in opaque truncated-subtraction atoms; pairs on different symbolic bases were never compared. Every pair in a space is now compared under the unit's `requires`, P6 frame facts and quantified-clause instances. A definite conflict refuses; a pair not proved apart is listed as `C6 trips unverified`.
  - GE2021: 0 conflicts, 2,489 unverified (geCopyFoldedWindow 1,390, unaryQROMSegCoh 782, gIdealIQFTRead 258, others 59). These need min-selector and quotient reasoning, and no checker or VM decides them at a point (the OCaml VM is resource-only).
  - Gidney2025: 0 conflicts, 0 unverified.
  - Control: GE2021 with every period halved is refused at 4,356 conflicts.
- **GE2021.** Its `.qec` stage was stale (an older preparation without `requires`). It was regenerated with the documented `--requires` recipe (owner approval, f5e28e89), and the stage now matches the listing.
  - formalrv-71's `adaptive-pitch`, `independent-trips` were reviewed and applied (e3dda447, off by default; corpus identical).
  - With the owner's approval, 71 installed the GE2021 listing at 16.304 d (was 23.939 d): 0 conflicts, 2,488 unverified.
- **Gidney2025.** 0e found false conjuncts (`2^w1 = w1`) in its `.qec` requires and fixed them (e976e7ad). The listing recompiled from the corrected `.qec` is byte-identical: no decision rested on the false facts.
- **VM routing refusal.** The refusal of gidneyCompare is the VM's parametric bound summing route reservations without their time separation; the true peak is about 12k of 121,680 qubits/µs. Reported to 0e.
- **Lean.**
  - `Trips.trips_ordered_indexed` and `sequential_ordered`: index-dependent times.
  - `Chain.loop_ordered` and `loop_trips_ordered`: the dependence link for loops.
  - All standard axioms.
- **CainXu2026.** formalrv-8e's final compile has been in P6 since 03:30; the lookup's P6 alone is more than 3 h, and qclaInitG takes 4,072 s. Next: profile the P6 pipeline pass (sub-timers under `SYSC_PROFILE`).

### 2026-10-04, later (commits 82a20d57, 686dcafe)

- **Compile speed (output byte-identical).**
  - P6's always-on late pass rebuilt the segment's `timed`/`infos` lists after every moved item, which is quadratic. Entries are now updated by position. On formalrv-8e's CainXu repro the round helper's segment placement went from 114.7 s to 6.3 s; Gidney2025 P6 went from 1,340 s to 1,041 s.
  - L3 now skips prover equalities that a valuation refutes, and keeps memos per scope: CainXu qclaCarry went from 233 s to 94 s.
  - Controls: Gidney2025 (62c276ff) and GE2021 (c43296e0) listings byte-identical, the corpus in 3 configurations, the L3 verdicts on both papers, and the listing mutation controls.
- **What remains of CainXu's time.**
  - P6 footprints (`compress`, `span_of`): about 6 ks on the lookup. They are fact-dependent, so a memo across fact contexts would not keep the output byte-identical.
  - L3's scan of symbolic-length write bands: about 40% of a QCLA unit's L3. Those identities are true or cannot be evaluated.
  - The final2 compile (started 03:30, before these fixes) is still in L3. The next one, from HEAD, measures the gain.
- **GE2021 at 16.304 d** is committed by formalrv-71 (94a1976d), with the 48-point sweep.

### All three paper listings accepted (2026-10-05)

| Paper | Listing | Checks | Open obligations (report-only) |
|---|---|---|---|
| GE2021 | 16.304 d, md5 c43296e0 (formalrv-71, 94a1976d) | every checker; C6 qubits fit at the point | C5 23; C6 trips 2,489 pairs not proved apart |
| Gidney2025 | md5 62c276ff | every checker | C5 2 (gLoop1, tailAfterPrimes) |
| CainXu2026 | md5 939f3f31 (formalrv-8e, 4a3e3d5e); declared 6.41e7 d at the paper point | every checker in 12,522 s (was > 16 h and out of memory): L3 929 bands, 0 open; C6 trips 464,007, 0 not proved; spans 3.9 M; C6 qubits fit | C5 40 |

Built from HEAD with 82a20d57 (P6), 686dcafe and 746533b1 (L3). The open C5 items were searched at the paper points with no violation; the GE2021 trip pairs are listed in full in the report.

### Compiler gaps found on CainXu2026 (2026-10-04, late)

- **`fuse-fanout` over a code with many logicals per block.** CainXu's fused fan-out family `PROD i . X[LogicData[(b+i)/1480][(b+i)%1480]]` places several members in one LP24 block. The staged compiler's family merges assume distinct blocks: the `blocks=distinct` side condition, the cat path that runs members' ladders together, and C2's emitted-family simulation (instances with distinct blocks only). The refusal (a symbolic logical index in a family member) is the first symptom. Support needs sequential ladders for members sharing a block, no cat concurrency across them, and C2 instances with shared blocks. Until then CainXu is compiled without `fuse-fanout`, which is conservative.
- **`pipeline-carry`** (R1, `Spacelike_chain`, unowned code labelled scratch) refuses on CainXu: "the box has no logical read to clone".

### S4 `fan-ladders` (2026-10-05)

The first item of the CainXu plan that the user approved (formalrv-8e; order S4, S1 phase 1, S3, S1 phase 2). It is an optional P2 pass: a dispatched ladder fans its check qubit out over a |0> workspace and returns the workspace to |0>. It is checked by an in-order copy-tracking rule for each arm (C2 and L1) and by a callers' rule for the workspace (C2 and L1). Details are in the design doc, §4.6a.

Controls:
- 16 arm-rule judgements.
- A stabilizer simulation of 7 LPProc arms (weights 66-413), each with its unfan-dropped control.
- 35 listing faults on two programs (ZZ 14, YY 21), all refused, also by L1 alone (`--no-k6`).
- The generic mutants.
- Corpus 66/66 byte-identical with the option off. GE2021 and Gidney2025 have no dispatch helper, so they are unchanged.

Bug found and fixed while testing: L1's callers' rule refused a correct workspace request that was batched by the ancilla bandwidth.

The CainXu compile with the option is formalrv-8e's.

### S1 phase 1: families whose members share a block (2026-10-05)

Second item of the CainXu plan. It is always on (no option) and changes nothing for a family whose members are proved to be distinct blocks. Details are in the design doc, §4.6a, and in F38-F40.

What changed:
- **P2.** `members_injective` proves "members are distinct blocks" (it was an assumed side condition). Only proved families run together or take the cat. The others run their members one after another, and a symbolic member index is dispatched.
- **C2.** The emitted-family instances inline dispatched calls and include members sharing a block, with straddling values around every literal divisor. A wide shape is sampled; it used to be skipped silently.
- **C6 trips** (found by the controls).
  - F38: an empty nested loop was charged a trip.
  - F39: a loop with one unreadable address was not compared at all, and the any-distance branch never reported a definite conflict.
- **L2** (F40, from formalrv-0e): it now judges a unit under its carried preconditions.

Evidence:
- Test: `cPrepMasked` on LPProc with `fuse-fanout`. C2 simulates 34 instances, 28 with members sharing a block. Every checker accepts, also with `cat-checks,fan-ladders`.
- Controls (`sysc_listing_mutants --family`): 7 of 7 refused or listed. The member-loop overlap is listed, not refused, because its trip count is symbolic.
- The injective path (the same program on the surface code) is byte-identical with and without `cat-checks`.
- Replays of the Gidney2025 and GE2021 dumps: no new refusal, and the same unverified counts.

Acceptance for the fused CainXu units (formalrv-8e runs it): no `C6 trips unverified` line for them, C2 family instances above 0 with shared blocks, and no `no instance ... found` obligation.

### S3: level loops at their own length (2026-10-05)

Third item of the CainXu plan: two optional passes, off by default, plus one always-on check. Details are in the design doc, §4.6a.

- **`presence-split`** (after `unroll-small`). A loop is cut at a presence's breakpoint. Each replacement is proved twice (`Sysc_lin`, then `Sysc_prove`), and the loop's work census must be the same before and after at sampled valuations. A cut that fails is not taken.
- **`dyadic-clocks`** (P6 fallback only). A trip span c·(n/2^s − 1), c·(n/2^s) or c·((n/2^s + 1)/2 − 1) gets a telescoping step and a closed-form total. P6 takes it only when it proves step ≥ span itself.
- **C6 spans** proves the fit with the dyadic facts, and the loop's end from the telescoped sum.
- **C6 trips** (always on) now proves a declared-step loop serial, by its fit or by the sequential test, and lists it otherwise. It was counted "not compared" with no check.
- **Lean** (`ProverFacts.lean`): `dyadic_double`, `floor_double`, `dyadic_half`, `dyadic_halves`, `telescope_down`, `telescope_up`, `telescope_shift`, `sumBelow_congr`. Checked by the Lean server; not yet in a lake build.

Evidence:
- Test: the six loop shapes of CainXu's QCLA (P, G, C levels, forward and inverse) on the surface code. All six are clocked and every checker accepts.
- `--clocks` controls: 18 of 18 refused, also with K6 off. `SYSC_SPLIT_MUTATE=1` (a cut one trip late) is not taken.
- The OCaml VM validates the clocked listing (n = 16, lg = 3) and refuses the unclocked one (`NONUNIFORM_LOOP`).
- Options off: corpus 66/66 byte-identical. The Gidney2025 and GE2021 dumps replay with no new refusal; their clocked loops are all serial by fit.

Open:
- A level with no trip at the point gives a call of span 0, which the VM refuses (`DURATION`). CainXu's C level at s = lg − 1 may be such a call at the paper point; this is with the VM owners.
- `2^E` trip spans (powerProduct) are not clocked by this rule.
- Whether to enable the two options on GE2021 and Gidney2025 is the user's decision; it changes validated listings.

## Open items, in the order I would take them

0. **Listing-level checkers for F16–F18** (before items 2–5; each runs on the final `Sys_ast`,
   symbolically, so it scales to the paper programs):
   - the C2 template check on the emitted helper bodies;
   - a demand check: every extraction, merge, decode and magic request of the `.qec`, with its
     trip count, appears in the listing;
   - the record discipline: each syndrome band is written before the decode that reads it and is
     read by exactly one decode.
1. **Hunt bugs before proving.** Each of these is cheap and targets a way the audit could be wrong.
   - *Witness sweep.* Re-run both VMs on each parametric listing at many parameter points meeting the
     `requires`, not only the witness.
   - *Census conservation.* Count the template operations the `.qec` demands at a point and compare
     them with the listing's expansion at that point.
   - *Mutation controls.* For every checker, a listing with one fault (a dropped round, a shortened
     span, an overlapping band, a missing route) must be refused.
   - *Prover controls.* Random integer points against every `Sysc_lin` verdict used by a pass.

   Record every bug as a finding in the design doc §7.
2. **C5 (allocation) and C6 dependences.** Checkers that recompute band disjointness and
   dependence order from the placed listing alone, with their Lean judgements and soundness theorems
   (`Layout.place_disjoint`, `Reorder.run_time_order` and `SyscallOrder.time_order_runs` are the
   lemmas they need).
3. **Symbolic bounds.** Prove that the declared span and widths bound the execution for every `ρ`:
   the per-loop period bounds its trips, the recursion bound `S(r) ≤ levels(r)·L` holds, and each
   presence is at most 1. Today this is a claim of P5 and P6.
4. **Completeness of work.** A Lean relation between a `.qec` statement and its template's
   operations, and a checker that the expanded program (P2's output) contains each. C2 already
   matches every emitted check and merge to a declared row; the converse (nothing demanded is
   missing) is not checked.
5. **Certificates in the kernel.** Export what C2, C5 and C6 checked, as `--lean-syscalls` does for
   C4, and re-check it with `decide +kernel`. Do it per unit so the paper programs stay feasible.
6. **Install the paper listings.** Generate `GE2021.sysprog`, `Gidney2025.sysprog` and
   `CainXu2026.sysprog` with the staged chain, with machine and spec inputs under each paper's
   `Resource/Inputs`. Replace the R2 kernel listing only with the owner's agreement.
7. **Artifact theorems.** Per paper: `ArtifactIsTheCompilation`, the instantiated soundness theorem
   and the paper-point figures, in `Resource/` of each paper folder.
8. **VM admission of GE2021.** The VM is frozen (owner formalrv-d5). The two refusals need its
   trip-by-trip fallback. Until then the admissible figure is the checker-certified bound, and the
   report says so.

## Rules that are easy to break here

`AGENTS.md` and the memory index load automatically. The ones that bite:

- **Many sessions share this working tree and one `.lake` cache.** Run at most one `lake build` at a
  time and announce it first. Check processes with CIM (`Get-CimInstance Win32_Process`).
- **Never edit `rules2.ml`, the shared `Sys_ast`, or the VMs.** They belong to formalrv-d5, and the VM
  is frozen. A VM defect is reported, not patched.
- **General passes only.** No pass, language form or VM rule may serve one paper.
- **Program stages are folders.** Read them through `Artifact_io.read_file`,
  `FormalRV.ProgramSource.readText` or `scripts/program_sources.py`. Never hand-edit a generated
  stage. No `#` comments in program files.
- **`unroll-small` must stay narrow** (`n ≤ 8`). Widening it cost GE2021 2.6 d on 2026-10-01, because
  a segment over 256 items is no longer pipelined (§4.6e).
- **A GE2021 compile takes about 11 minutes and a few GB.** A full CainXu VM replay takes about
  30 GB, so run one at a time.
- **Commit only when the owner asks, and stage only your own hunks.**

## How to report

Give the owner a completion percentage and the count of fully proved statements. Say plainly what is
proved, what a checker certifies without a proof, and what is trusted. Report every bug found, with
the audit number it would have changed.
