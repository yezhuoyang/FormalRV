# Plan: a differential campaign over the resource VM

For the repository owner. Plan only: no generator was run and no VM file was touched to write it.

Labels. **REPO** = `ftq_vm/ocaml/resource_vm.ml` as it is in the tree (sha1 0c7b5817…, 5,394 lines;
the number after REPO is a line of that file). **MEASURED** = from this week's work, with its folder.
**PROPOSAL** = what this plan asks for. `S` = `compiler/_scratch`.

Terms, once:
- *Walk*: the VM reads a statement and lays its time, qubits and services on a timeline.
- *Summary*: the result of walking a gadget body or a loop body once, kept as numbers plus *ports*
  (the qubit and record sites it touches, as address expressions).
- *Symbolic*: a loop index or a gadget argument kept as a name with bounds instead of a number.
- *Written-out form*: the same program with every loop unrolled and every index a number.
- *Differential test*: the same program given to two evaluators that must agree; here mostly the
  looped listing against its written-out form.
- *Wrong admission*: the VM validates a listing whose written-out form it refuses.
- *Under-count*: both validate and a figure of the looped form is below the written-out form.

## 1. Recommendation and total effort

1. **Run the campaign in four stages; about 95 agent-hours, 4 to 5 calendar days with three sessions
   in parallel.** Stage 0 builds one shared harness (8 h). Stage 1 covers the 19 mechanisms that have
   never had a differential test (40 h). Stage 2 covers pairs of mechanisms (30 h). Stage 3 is the
   paper-scale checks (12 h plus machine time). Section 8.
2. **Add one switch to the VM first: "every loop trip by trip".** It turns the VM into its own
   written-out oracle for any listing, at any scale that is affordable, and it is the single most
   useful thing the campaign needs (section 3, PROPOSAL O1).
3. **Start with records, deferred obligations and the parametric walk.** They carry the most
   reasoning per line and have had no adversarial test (section 2, rows 8, 9, 13, 14).
4. This is testing. It can show holes; it cannot show there are none (section 8, last part).

## 2. Inventory: where the VM does not walk operation by operation

37 mechanisms. "Tested this week" means a differential test with an independent truth, not the
591-program corpus (which only shows that a change did not move existing results).
Status: **yes** = a dedicated differential with conflicting cases; **partly** = touched by another
mechanism's test, or only one figure checked; **no** = none known to me.

### A. Loops

| # | Mechanism | REPO | What it assumes | Tested this week |
|---|---|---|---|---|
| 1 | `every` loop walked once, trips overlapping | 4068, 4114 | Every trip is the body shifted by the period; at most `ceil(span/period)` trips run at once. | **yes** for the qubit peak (92: `S/ge2021-gaps-20261002/peak_probes`, 41 probes x 29 trip counts x 6 pitches; mine: 600 random, `S/vm-peak-staircase-20261006`). **partly** for services. |
| 2 | Split regions (quotient, residue, truncated subtraction, presence) | 465–474, 4178 | An expression is affine on each region; regions are walked separately and laid side by side; the parent compares regions by their address hulls. | **yes** (92: `guardF/attack` matrix, 1,437 cases; peak probes). |
| 3 | Residue-class walk and merge | 527, 4056, 2413 | A body that depends on `i % m` is walked once per class and the class summaries are united as exclusive alternatives. | **no** (one probe, `a4`, is refused through an unhandled request: a likely bug, reported). |
| 4 | Cross-trip checks on ports (`repeat_ports`) | 1844, 1876 | Sites of different trips are translates by the loop coefficient; pairs are compared by box, exact or gcd tests (fix G). | **yes** for allocations (92: matrix + adjacent, 2,055 cases; mine `S/vm-cold-walk-20261005/unsound`, 700). **partly** for borrowed sites. |
| 5 | `step` loops and declared trip clocks | 3750, 3771, 3857 | Trip v+1 starts a declared, index-dependent step after trip v; each trip fits its step; the horizon is the closed-form sum of steps. | **partly** (92: 18 `step` cases in `adjacent`). |
| 6 | `step` treated as `every`, `every` treated as `step` | 229 (comment), 3499 | A step that does not read its index is a period; an `every` loop under a step loop may be summed as a step loop. | **no**. |
| 7 | Loop headers: single trip inlined, never-running loop, shifted lower bound, 0/1 "optional" loop | 3997, 4015, 4024, 4034 | A loop of exactly one trip is inlined; a bound in [0, 1] is charged as taken; a lower bound affine in an outer index is re-indexed. | **partly** (0/1 guards in my rule-E test, 340 programs). |
| 8 | Triangular (relational) bounds | 378, 381 | An inner bound that depends on an outer index narrows intervals where the box fails. | **no**. |
| 9 | Gap base | 4244 | A start that varies with the loop index becomes a timing base if earlier work has ended by its minimum. | **partly** (its author's 600 synthetic cases, 2026-10-05, per `docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md`; no outside attack). |
| 10 | Bounded-table trip counts and table-derived steps | 4037, 3629, 3492 | A count read from a table with declared bounds is charged at its upper end; the trips that run are a prefix. | **partly** (mine: 200 cases on one obligation path, `tools/synth_c.py`). |

### B. Calls and reuse

| # | Mechanism | REPO | What it assumes | Tested this week |
|---|---|---|---|---|
| 11 | Exact-key summary cache, its two generations and `FORMALRV_VM_CACHE_LIMIT` | 2440–2447, 4481 | A summary depends only on (gadget, arguments, bounds of the symbols in the arguments). Old entries are dropped in generations. | **no**. |
| 12 | Wide-range summary | 4537 | A summary proved for a loop's whole index range holds on each region. | **no**. |
| 13 | Parametric walk and instantiation | 4793, 3318, 3280 | A formal walked as a symbol over [0, 2^128] gives a summary valid for every value; bounds that cannot hold for all values are deferred as obligations and checked at instantiation. | **no** (a switch exists: `FORMALRV_VM_NO_PARAM`). |
| 14 | Param-exclude and its retries | 4848, 4867 | A formal the walk cannot keep symbolic is kept at the caller's value; "affects speed only". | **no**. |
| 15 | Which formals are tried (`param_formals`, `symbolic_formals`) | 2724, 1203 | Text scans decide eligibility; "affects only speed". | **no**. |
| 16 | Reuse by address translation | 2618, 3247 | A flat gadget's summary moves with its arguments. | **yes** (mine: 1,500 listings x 2 modes against `NO_REUSE`, `S/vm-reuse-translation-20261006`; 92: `specs/review/vm_perinst`). |
| 17 | Non-affine argument abstraction | 4283, 4387 | A non-affine argument is one interval symbol inside the call; the summary must not mention it (fix F). | **yes** (mine 700; 92 matrix 1,437 + adjacent 618). |
| 18 | Table-argument abstraction (rule E, off by default) | 169, 4409 | The same for a table read at the loop index. | **yes** (mine: 340 programs x 2 modes). |
| 19 | Lifted arguments | 4339 | An affine argument read only by spans and counts is replaced by a symbol over its range. | **partly** (92: 42 cases in `adjacent`). |
| 20 | Span of a call that varies; point-wise span check (F5) | 4471, 682, 702 | A callee's span is compared with its contract at every point of the region, by formula. | **no**. |

### C. Ownership, records, obligations

| # | Mechanism | REPO | What it assumes | Tested this week |
|---|---|---|---|---|
| 21 | Compositional frame check, and its index | 1592 | A callee's ports stand for its qubits; overlap is decided by intervals over symbol boxes. Fix B made the index faster with "the same answers". | **partly** (B: corpus identity only). |
| 22 | Deferred disjointness obligations and their per-loop interning | 323, 361, 2020, 2672 | Shapes that differ through a parameter are assumed apart and checked later; thousands of obligations of one loop are merged into interval unions; loops take hulls of them. | **no**. |
| 23 | Record bands and readiness (`check_records`, cross-trip reads) | 1747, 1780, 1818 | A read is ready if every write or decode issued before it has completed; across trips by translation. | **no** in effect: 92 found no conflicting record variant to build; my 362 runs showed no difference. Nobody has produced a refused record case and its loop form. |
| 24 | Retained and handed-off storage | 2044, 3433 | Storage a trip keeps must form one contiguous interval per region; it is transferred at the summary's end. | **partly** (peak only: probes `r*`, `h*`). |
| 25 | Root program checked flat, bodies checked compositionally | 2059 | Two different checkers must agree on straight-line code. | **no**. |

### D. Time, services, figures

| # | Mechanism | REPO | What it assumes | Tested this week |
|---|---|---|---|---|
| 26 | Timing bases and exact spans | 3404, 3415 | After a statement of varying length, later statements are laid from a base at its upper bound. | **no**. |
| 27 | Service-busy windows | 2559 | A summary reserves services only inside one window; outside it, none. | **partly** (designed 2026-10-04 with its own tests; no outside attack). |
| 28 | Service staircase F1 | 2590 | At most `o` trips reserve at once; steps at trip window ends. | **partly** (its author's 1,650 random listings, `docs/design/VM_GE2021_REFINEMENTS.md`; no outside attack). |
| 29 | Qubit staircase H (not installed) | patch | The same for qubits, with retained storage. | **yes** (92: `peak_probes/H`, 4,980 random runs; mine 600). |
| 30 | Sums: Σ in spans and steps, closed forms, term-by-term fallback (F4) | 815, 735, 3857, 3869 | A sum over a symbolic range has a closed form, or is added term by term up to a limit (`FORMALRV_VM_SUM_TERMS`, 799). | **no**. |
| 31 | Qubit-time volumes and location counts | 2528, 4141 | Volumes multiply by trip counts. MEASURED over-count for retained storage (`r0_plain` 495,400 against 386,200). | **no**. |
| 32 | `case` arms, guard (`when`) arms, exclusive alternatives | 3550, 3602, 2413 | Arms are united; a guard is charged as taken. | **partly** (92: 42 `case` cases; probes `c1`–`c5`). The exclusive `else` arm: **no**. |

### E. Contracts, maintenance, classical memory, modes

| # | Mechanism | REPO | What it assumes | Tested this week |
|---|---|---|---|---|
| 33 | Contract checks (`apply_contract`, `service_window`, per-instance footprints, `--require-specs`, `--exact-footprints`) | 3130, 1008, 2460–2469 | A printed contract bounds every instance of the gadget; the caller is then charged the contract. | **partly** (92: review sets `specs/review/vm*`, `vm_perinst` with a fuzzer; not loop-against-written-out). |
| 34 | Measured-services mode against default mode | 3083, 3228 | Measured demand never exceeds the contract. | **no**. |
| 35 | Maintenance: background blocks, `round_body` measured once, decode batches, streamed decodes | 2872, 2914, 4928, 4577 | One measured round body stands for every maintained block; decoders keep up over a window. | **no**. |
| 36 | Classical-memory sweep and record liveness | 2199, 2228, 2325 | Live record and syndrome bits per frame; loops repeat a frame's profile; event order at one instant matters (the defect of the first H prototype). | **no** (found only because the corpus happened to show it). |
| 37 | Expression machinery under all of the above: interval evaluation, truncated subtraction by pieces, pinned table values | 927, 735, 246 | Interval arithmetic is an over-approximation for every operator, including `/`, `%`, `^`. | **no**. |

**Count: 37 mechanisms; 7 "yes", 11 "partly", 19 "no".**

## 3. Oracles

| Oracle | What it is | Catches | Cannot catch |
|---|---|---|---|
| (a) Written-out listing | Loops unrolled, indices numbers, calls kept or inlined. The harness writes both forms from one description. | Wrong admissions and under-counts of anything a loop or a symbolic call does. | A bug the two forms share: the primitive rules, the frame checker on numbers, the sweep. Not affordable above about 10^4 trips. |
| (b) The VM with a switch off | Same listing, one mechanism disabled. | Exactly that mechanism, at any scale the slower run affords. | Everything else. |
| (c) Python reference VM | REPO `ftq_vm/sysprog.py:951` `execute`, an independent operation-by-operation interpreter, already used as an oracle in `ftq_vm/test_ocaml_symbolic.py:34`. | Shared bugs of (a): primitives, ownership, readiness, peaks on small flat programs. | Anything large; newer syntax (92 reports 42 footprint listings it does not parse). Its own coverage must be checked first. |
| (d) Independent time sweep | A short script that sorts the written-out statements by time and counts live qubits, services, record states. Exists for qubits (`peak_probes/run.py`, `sweep`). | Figure errors in both VM forms. | Verdicts that need ownership rules, unless extended. |

Switches that exist (REPO):

| Switch | Line | Disables or selects |
|---|---|---|
| `FORMALRV_VM_NO_REUSE=1` | 4483 | reuse by translation (#16) |
| `FORMALRV_VM_NO_PARAM=1` | 2757 | parametric walks (#13–15) |
| `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1` | 169 | turns rule E on (#18) |
| `FORMALRV_VM_STAIRCASE_GROUPS=1` | 2587 | coarsens the service staircase to one step (#28) |
| `FORMALRV_VM_CACHE_LIMIT`, `FORMALRV_VM_SUM_TERMS`, `FORMALRV_VM_STRUCTURE_LIMIT` | 2440, 799, 2435 | cache size (#11), term-by-term sums (#30), work limit |
| `FORMALRV_VM_PARTITION_FACTOR=K` | 4232 | work limit: a loop of n trips is cut into at most max(256, K·n + 1) exact regions (default K = 2; #1–10). Pinnacle's `pnLoop1` entry loop (127 trips, cut to single trips by its address bits) needs more than 2n + 1 with residue-class attempts |
| `FORMALRV_VM_ACTUAL_SERVICES=1` | 3083 | measured-services mode (#34) |
| `FORMALRV_VM_CM_EXPORT_HULL=N` | 3904 | a frame's classical exports above N kept as one hull per register, shape and read class (possible writes): classical-memory figures and record-liveness protocol counts become upper bounds; the verdict is unchanged unless a `classical_memory` capacity is declared (vm_equiv at N=0: 1,860 pairs the same outside those fields; peaks never below the exact ones on 512 listings). With it, a parity family over more than 4,096 terms whose bands are not affine in its index (Pinnacle's tail parity reads `c[base + pnPrime*(v/D) + v%D]`) is bounded by interval arithmetic over the index and the enclosing ranges instead of refused (PARITY_FAMILY); the report counts them (`parity_families_by_interval`) |
| `--split-symbolic-operators` | 529, 1232 | an operator of a span, step or time with no closed form whose operands mention loop indices (`2^i` under a loop over i) names those indices as a nonaffine operand does, so the owning loop cuts its trips exactly (#37); without it such a listing is refused (NONUNIFORM_LOOP). Recorded in `provenance`; test `ftq_vm/ocaml/test/cases/symbolic_operator_split.cases` (2026-10-25, Pinnacle's `pnLoop1` window address bits) |
| `--classical-memory`, `--exact-footprints`, `--require-specs`, `--report-contracts` | 2460–2469 | #36, #33 |

Switches to add (PROPOSAL; each is a few lines that take an existing fallback path):

| # | Switch | Effect | Oracle for |
|---|---|---|---|
| O1 | `FORMALRV_VM_TRIP_BY_TRIP=1` | Every loop region is halved to single trips (the path a partition request already takes). | #1–10, 12, 19–24, 26–32: the VM becomes its own written-out form. |
| O2 | `FORMALRV_VM_NO_ABSTRACT=1` | A non-affine argument always takes the exact fallback. | #17, #19 |
| O3 | `FORMALRV_VM_NO_RESIDUE=1` | Residue classes off; blocks instead. | #3 |
| O4 | `FORMALRV_VM_NO_GAP_BASE=1` | The rule's own fallback, always. | #9 |
| O5 | `FORMALRV_VM_NO_SUMMARY_CACHE=1` | Exact-key cache and wide summaries off. | #11, #12 |
| O6 | `FORMALRV_VM_FLAT_BOXES=1` | No service or qubit staircase. | #28, #29 (figures must be >= the staircase) |
| O7 | `FORMALRV_VM_NO_INDEX_PRUNE=1` | The frame index answers by the whole-list scan. | #21 |

Each switch must itself be gated: with the switch on, the corpus verdicts must not change.

## 4. Generators

Existing, to reuse:

| Path | Author | Covers |
|---|---|---|
| `S/ge2021-gaps-20261002/guardF/attack/{common,matrix,adjacent}.py` | 92 | 38 argument expressions x 6 uses, pipelined and serial (1,437); 13 adjacent constructs (618). #2, #4, #17, #19, #32. |
| `S/ge2021-gaps-20261002/peak_probes/run.py`, `H/attack.py`, `H/hand.py`, `H/ties.py` | 92 | Qubit peaks of pipelined loops, 41 probes, scans, random runs, ties at one instant. #1, #2, #24, #29. |
| `S/ge2021-gaps-20261002/specs/review/vm_perinst/{fuzz,special,sets,regress4}.py` and `review/vm*` | 92 | Contract footprints per instance; reuse bug listings. #16, #33. |
| `S/ge2021-gaps-20261002/guardF/{cost/scale.py,ge/extract.py,ge/scan.py,ge/strides.py}` | 92 | Scaling, GE2021 one-call extracts, static scans. Stage 3. |
| `S/vm-cold-walk-20261005/unsound/gen.py` | this session | Non-affine argument x 10 callee uses, loop against written out. #17, #4. |
| `S/vm-cold-walk-20261005/tools/{synth_a,synth_c,synth_e}.py` | this session | Table read at a formal; bounded-table step obligation; rule E with declines. #10, #14, #18. |
| `S/vm-peak-staircase-20261006/tools/gen_h.py` | this session | Split and plain pipelined loops, retained storage, second band, gadget and call forms; peak never below written out. #1, #2, #29. |
| `S/vm-reuse-translation-20261006/tools/gen_i.py`, `scan_reuse.py` | this session | Flat gadgets mixing fixed, one-formal and two-formal sites, private cells and records, against `NO_REUSE`. #16. |
| `S/vm-cold-walk-20261005/tools/{corpus_diff,corpus_report}.py`, `S/vm-peak-staircase-20261006/tools/c4_report.py` | this session | The four-configuration corpus comparison. Gate, not a differential. |

New generators (PROPOSAL). Properties checked by all: P1 no wrong admission; P2 no figure below the
oracle (runtime, peak qubits, each service, instruction and call counts, volumes, classical bits);
P3 reported, not required: how often the figure equals the oracle, and how often the loop form is
refused where the oracle validates.

| Generator | Mechanisms | Parameter space | Oracles | Target |
|---|---|---|---|---|
| G1 records | #23, #36 | Writers, decoders and readers of record and syndrome cells at addresses affine in one or two indices; reads before, at and after the write's completion; pipelined and serial; reads in the caller, in a later trip, in a later loop; `source` cells; parity families. The generator must first show it can produce refused written-out forms. | (a), (c), (d) extended to record states | 3,000 |
| G2 obligations | #22, #13, #14 | Gadgets with two address formals in one register, called from loops whose arguments differ by a parameter-dependent offset, so that disjointness is deferred; thousands of groups per loop to reach the interning; arguments chosen so that some instantiations collide. | (a), (b) `NO_PARAM`, O1 | 2,000 |
| G3 parametric walk | #13–15, #11, #12 | Call trees 2 to 4 deep; formals used as addresses, counts, guards, table indices, non-affine operands; the same gadget called at many argument tuples, in loops and out; cache limit forced to 1, 2, 8. | (b) `NO_PARAM`, O5, (a) | 3,000 |
| G4 step loops | #5, #6, #30 | Steps affine, quadratic, table-derived, Σ-valued; bodies that fit and that overrun by 1 ns; nested step in `every` and the reverse. | (a), (d) | 2,000 |
| G5 residues and headers | #3, #7, #8 | `i % m` and `i / m` together for m in 2..64 and trip counts around the 4-block threshold; single-trip, empty and 0/1 loops with bounds affine in an outer index; triangular nests. | (a), O3 | 2,000 |
| G6 time | #9, #26, #20 | Statements of varying length followed by fixed ones; starts affine in the index; callee spans that vary and contracts 1 ns tight. | (a), O4, (d) | 2,000 |
| G7 services | #27, #28, #34 | Bodies with service demand in a sub-window; regions split; default against measured mode; capacities set 1 unit below the true peak. | (a), (d) for services, O6 | 2,000 |
| G8 arms | #32 | `case` on index, on a quotient, on a record; `when` guards; `else`; arms with different spans, allocations, records. | (a) with each arm selection written out | 1,500 |
| G9 contracts and maintenance | #33, #35 | Gadgets with contracts tight by 1 on each field, called at instances with different footprints; maintained patches with `round_body`, decode batches, streamed decodes with windows at the limit. | (a), independent count as in `vm_perinst` | 2,000 |
| G10 expressions | #37 | Random expressions over `+ - * / % ^`, tables, Σ, on small index boxes: the interval the VM uses against the exact set of values. Needs a tiny `--eval-interval` entry point or a unit test in OCaml. | exact enumeration | 20,000 expressions |
| G11 ownership base | #21, #24, #25 | Flat programs (no loop) with allocations, borrows, hand-offs, releases, at random addresses and times, in the root and inside a gadget. | (c), O7 | 3,000 |
| G12 volumes | #31 | The `gen_h` space; compare `location` fields. | (a), (d) | 1,000 |

## 5. Cross-mechanism cases

The three holes were interactions. PROPOSAL: a *composer*. Each mechanism contributes a small
listing fragment with holes (a loop header, an address form, a call form, a contract, a guard). The
composer nests or sequences two fragments, fills the holes from a shared parameter draw, and writes
the looped and written-out forms. Pairs are then enumerated, not invented.

Rows and columns are groups of section 2. **T** = a test this week exercised the pair with
conflicting cases; **t** = touched without conflicting cases; blank = not covered.

| | loop overlap/split (1,2,4) | step, headers, gap (5–10) | param walk, cache (11–15) | translation (16) | abstraction (17–19) | obligations (22) | records (23) | storage (24) | services, staircases (27–29) | arms (32) | contracts (33) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| loop overlap/split | T | t | t | T | T | | t | t | t | t | |
| step, headers, gap | | t | | | t | | | | | | |
| param walk, cache | | | | t | t | | | | | | |
| translation | | | | T | | | t | | | | t |
| abstraction | | | | | T | | t | | | t | |
| obligations | | | | | | | | | | | |
| records | | | | | | | | | | | |
| storage | | | | | | | | | t | | |
| services, staircases | | | | | | | | | t | | |
| arms | | | | | | | | | | t | |
| contracts | | | | | | | | | | | t |

Of 66 unordered pairs (diagonal included), 5 are covered with conflicting cases and 18 touched; 43 are
blank. Priority order for the blanks: any pair with records; any pair with obligations; param walk
x loop split; translation x abstraction; staircases x storage hand-off; arms x records.
Target: 300 composed cases per pair, 66 pairs, about 20,000 cases.

## 6. Paper-scale checks

| Check | GE2021 | Gidney2025 | CainXu2026 |
|---|---|---|---|
| One-call extracts, VM against VM with a switch | MEASURED: 7 extracts exist (`guardF/ge`), 21–31 CPU s each; `NO_REUSE` 75–260 s each, equal in every figure (`S/vm-reuse-translation-20261006/out/ge_extract.log`). Repeat with `NO_PARAM` and O1–O7. | Extract tool exists for the cold listing (`S/vm-cold-walk-20261005/tools/mkcut*.py`); the listing it used is no longer in scratch and must be regenerated. | No extract tool yet; a full replay needs about 30 GB (owner's memory rule), so extracts only. |
| Single gadgets at paper arguments, trip by trip (O1) | Affordable for gadgets up to about 10^4 trips. | The `gLoop1` cut walks in about 80 CPU s (MEASURED, `S/vm-cold-walk-20261005/out/RESULTS_G.txt`); one trip written out takes 30–50 s. | As GE2021. |
| Static scans for a hole's shape | MEASURED: `scan_reuse.py` (translation), 92's `strides.py` (two strides), `scan.py` (non-affine arguments). One scan per future finding. | same tools | same tools |
| Declared span against the VM's runtime bound | PROPOSAL: compare the listing's own top-level span with `runtime_upper_bound_ns`. | The coordinator reports agreement to the nanosecond; not measured by me. | PROPOSAL |
| Compiler's own census against the VM's counts | PROPOSAL: the compiler prints a `resource { … }` line per listing; compare each count with the VM's `location` counts. | same | same |
| Full listing with a switch off | Not affordable for `NO_REUSE` (3x to 9x of an 80-minute, 4.6 GB run). Affordable candidates must be shown on extracts first. | not attempted | not affordable |

## 7. Process

- **Home.** `python scripts/codemap/codemap.py where …` names the area "FTQ VM" (`ftq_vm/`), and
  AGENTS.md says reusable regression examples belong in VM tests. PROPOSAL:
  - `ftq_vm/differential/` for the harness, the composer and the generators (Python);
  - `ftq_vm/fixtures/differential/<finding>/` for each found counterexample: the looped listing, its
    written-out form, and a one-line JSON with the expected verdict of each (no `#` comments in listings);
  - `ftq_vm/test_differential.py`: runs every fixture, and each generator at a fixed seed with a small
    count (about 2 minutes in total), so the suite keeps the campaign alive;
  - `docs/design/VM_DIFFERENTIAL_CAMPAIGN.md` for the inventory table, kept current: a new symbolic
    rule is not installed without a row and a generator;
  - `docs/codemap/areas.json` updated in the same change.
- **A finding.** (1) Minimise to the smallest listing. (2) Write the written-out witness and record
  both verdicts on the tree VM. (3) State the mechanism with file and line. (4) Scan the three paper
  listings for the shape. (5) Fix as its own patch against the tree file, with the four-configuration
  corpus, the suite, and the generator that found it at ten times the count. (6) Another session
  re-checks with its own binaries and listings. (7) Owner approval. (8) The fixture goes into the suite.
- **Conservative losses** (loop form refused, written-out form validated) are logged per mechanism
  and reported, not treated as findings.
- **Stopping rule.** A mechanism is closed for the campaign when its generator has run its target
  count with conflicting cases present (the generator must report how many of its cases are refused
  in written-out form; a generator that produces none has tested nothing), with zero wrong admissions
  and zero under-counts, on two seeds, after the last fix that touched that mechanism. The campaign
  stops when every row and the priority pairs are closed, or when a stage finds nothing in twice its
  target count. Any later VM change reopens the rows it touches.

## 8. Effort, order, limits

| Stage | Content | Agent-hours | Wall time | Parallel | Memory |
|---|---|---|---|---|---|
| 0 | Harness: one listing description to looped and written-out forms; runner for two modes and four configurations; oracle (d) for qubits, services, records; switch O1 (and its gate); check that oracle (c) parses what the generators emit | 8 | 1 day | 1 session, then shared | < 1 GB |
| 1 | The 19 untested mechanisms: G1–G12, in the order G1, G2, G3, G11, G10, then the rest; switches O2–O7 as needed | 40 | 2 days | 3 sessions, one generator each | 6 VM processes of < 100 MB each per session |
| 2 | Composer and the 43 blank pairs, priority pairs first; the 11 "partly" rows brought to "yes" | 30 | 1.5 days | 3 sessions | as stage 1 |
| 3 | Paper-scale: extracts with every switch for GE2021; regenerate the Gidney cold listing's cuts; CainXu extract tool; span and census comparisons | 12 + machine time | 1 day | 1 session; extracts run 2 at a time | about 0.6 GB per extract; never a full CainXu replay |
| each finding | minimise, fix, gate, outside re-check | 4–8 | half a day | — | — |

Total without findings: about 90 agent-hours plus the harness review, 4 to 5 calendar days.
This week's rate was one hole per day of adversarial work; plan for three to six findings.

What the campaign can and cannot establish:
- It can show a wrong admission or an under-count, with a witness anyone can rerun.
- It cannot show absence. Its reach is the generators' parameter spaces: small address ranges, short
  loops, two or three nested levels.
- Oracles (a) and (b) share the VM's primitive rules. Only (c) and (d) are independent of the OCaml code.
- A paper listing differs from every generated case in scale and in shape. The scans and extracts of
  stage 3 are the bridge, and they are per-shape, after the fact.

## 9. What would give more than testing

- **Realistic to state and prove in Lean** (small, arithmetic, self-contained):
  - the pairwise band test of fix G: for integers in a box, the three tests decide `d >= w1 or d <= -w2`;
  - the staircase lemmas (F1 and H): the step curve bounds the number of trips in flight at every instant;
  - interval evaluation: the interval of each operator contains every value (#37);
  - hull of an obligation over a loop index (#22);
  - translation of a flat summary under the conditions of patch I (#16).
  Each is a lemma about the rule, not about the OCaml text; the link to the code stays by review and
  by a differential test of the rule's implementation against the lemma's statement.
- **Possible with real effort**: a Lean model of the written-out semantics (allocation, borrow,
  release, readiness, peaks) and a proof that one `every` region's summary is sound for it. The
  repository already has an older Lean system layer (`FormalRV/System`); this would be weeks.
- **Not realistic**: a machine-checked statement about `resource_vm.ml` as a whole. It is 5,400 lines
  of untyped-in-spirit OCaml with string-keyed tables, exceptions as control flow, and caches whose
  validity is argued in comments. The parametric walk with retries, the cache generations, the
  classical-memory sweep and the maintenance accounting are in this class.

## 10. Top risks

1. **Records (#23, #36) may hide more than qubits did**, because nobody has yet built a refused
   record case to test against. Until a generator produces conflicts, "no difference" means nothing.
2. **The parametric walk and its obligations (#13, #14, #22)** decide the paper-scale results, and their
   soundness rests on "every rule is sound for all values in a symbol's bounds", a property of the
   whole file that no test has attacked directly.
3. **The oracles share code with what they test.** A wrong primitive rule or a wrong frame check on
   plain numbers passes every loop-against-written-out test. Stage 0 must bring the Python reference VM
   and the independent sweep to the point where they can be used on every generator's flat form.
