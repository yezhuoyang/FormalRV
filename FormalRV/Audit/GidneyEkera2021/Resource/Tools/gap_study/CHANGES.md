# Rewrite of GAP_AND_SENSITIVITY_2026_10_02.md, 2026-10-07: what changed and why

Files in this folder (copies; the originals in the parent folder and the published report are untouched):
`report_template.md`, `fill_report.py`, `make_tables.py`, plus `admission_shim.py` (new) and the generated
`preview.md`, `sweep3_table.json`, `admission3/`, `terms/`.

Binding inputs of the rewrite: (1) baseline machine = the title estimate's resource figures
(`paper_title.machine`), factory as a system service, never described by distillation internals; (2) scope, as
corrected by the user: logical error IS accounted at the `.qppm` layer (printed L = located sum of stated rates ×
counted locations, `<= E + 2·L`, `Pr ≥ q − E − L`); OUT of scope are choosing the code distance or a factory
variant by an error argument, factory error modelling, and fault-tolerance obligations in the compiler or VM;
(3) the compiler's new options and strict VM mode; (4) the VM's seven defects; (5) results filled by script;
(6) keep what is still true; (7) labels on every figure.

## Revision after the user's correction (logical error at the `.qppm` layer)

The first pass removed every error-rate statement. Corrected:
- Section 4.3 "Errors and success probability" restored with E1 to E9, revised under the rule:
  - E1 states only what the paper's own law (non-factory cells × cycles × 10⁻¹⁵) implies at our duration. It is
    recomputed by `make_tables.py`: rounds = program end ÷ the listing's round (1.09 × 10¹² at 1,075 ns), on the
    script's 9,728 cells: 10.6 expected failures per run, against 0.18 for the paper. The d = 31 to 33
    recommendation is gone.
  - E2, E3, E4, E5, E8 and E9 restored. E2 now cites the script run, because section 6.1 no longer carries
    retry columns.
  - E6 replaced by a neutral row: the paper's magic-state figure (14.7% over 2.698 × 10⁹ states, 5.43 × 10⁻¹¹
    per state, computed from the paper model) is taken as given and enters pT. No distillation level or
    level-1 distance appears.
  - E7 rewritten for the current accounting. A paragraph above the table gives the printed noise block and row
    as installed: L = pL·N_L + pT·N_T + pI·N_I with N_I = V; measurements and |Y+> share pL, where the
    2026-10-02 decision names pM and pY separately. It cites the proofs and the scheduled-layer evaluation
    (`location_bound.py`: V·ε + M·q + Q·μ).
  - E7's values are generated. From the VM's `location` counters when the baseline verdict carries them: V,
    M, Q_CCZ, Q_T, L at the paper's rates, and the break-even rates for L ≤ 0.01. Before that, sound lower
    bounds available now: V ≥ 9,493 data blocks × the run's rounds = 1.04 × 10¹⁶; magic counts from the static
    calculator (2,714,641,288 CCZ-type, 25,606,545 T).
  - With the paper's ε = 10⁻¹⁵ per block-round, L ≥ 10.5, so the bound is vacuous at the paper's rates. The
    report attributes this to the schedule's length, not to the method. Break-even: ε ≤ 9.6 × 10⁻¹⁹ per
    block-round and μ ≤ 3.6 × 10⁻¹² per state.
- Summary item 6 restored: E1's figure and the E7 verdict, with no distance recommendation. The open-points item
  is now 7.
- Item 1: "that factor is the paper's and is not assessed here" replaced by "that factor is the paper's. Ours is
  the `.qppm`-layer bound of section 4.3".
- Header **Scope** rewritten to the corrected rule.
- Section 3: the "Retry risk" and "Expected time with retries" rows restored. Distillation appears only as "14.7%
  magic states (the paper's figure for the service)"; the level-1 6.4% citation stays out.
- Section 4.4: the approximation bound, the topological error charged over every non-factory cell, and "a
  magic-state error figure and the retry accounting" restored.
- Section 6.5: the caution about decoherence at a stretched cycle restored, without the sentence "it would not
  run".
- Section 7, U6: the reference to E9 (no retry term) restored.
- Section 8: two correction rows restored (the ledger's "15 expected failures", now 10.6 at this listing; the
  README's `1/16 − E − L` row). The row that recorded the removal is replaced by three rows: the distance
  recommendation removed, E6 replaced, E7's "not printed" corrected.
- Kept out as before: the paper-optimizer columns and re-run figures in 6.1 and 6.7, which choose distances by
  error budgets.
- Caveat: the strict-mode VM verdict may not include the `location` block (earlier verdicts that had it were
  default or measured-services runs). If it does not, E7 keeps the lower bounds and shows "pending" for the VM
  counts; a count-only VM run (`FORMALRV_VM_LOC_COUNT_ONLY=1`) would supply them.

The table below describes the first pass; where it conflicts with this section, this section holds.

## Report text, section by section

| Section | Change | Why |
|---|---|---|
| Header | Says what the 2026-10-07 rewrite changes; adds a **Scope** paragraph (time and resources only; d = 27 is the paper's input); `L:N` line citations replaced by `G:name` gadget citations; a **Labels** paragraph defines VM-admitted (strict mode) and compiler-checked | (2), (7); line numbers of the old listing do not name the same statements in the new one, gadget names survive recompiles and match the stage folder's files |
| 1, status block | Replaced the long bullet list by: how the VM is run (strict `--require-specs`, no `--exact-footprints`, why); the baseline's verdict (generated: pending, admitted with peaks, or refused); the sweep count (generated); a table of the seven VM defects with their state and commits (9351f04a, 14fe0459, a10cb1c0, 067ead42; A in the owner's gate; R3 open); what the VM checks and does not (no route check yet); the previous listing's measured-services admission as history | (3), (4); the old block described measured-services admissions as the evidence |
| 1, items | Item 1: baseline days and ratio generated, labelled; the single allowed sentence on the title's "8 hours"; the section-2 point separates compiler and machine changes. Item 4: the cause table regenerated (floor at the 1,075 ns round, measured magic wait, frame updates, decode input, remainder); the routing-bandwidth term moved to an editor's note until the routing points show whether member extraction is still routing-bound. Item 5: every number a per-point placeholder. Old item 6 (expected logical failures, d = 31 to 33) removed. Old item 7 rewritten as item 6 (open points) | (1), (2), (5) |
| 2 | Rewritten for the new listing: inputs with md5s, compiler built from a `git archive` of HEAD e9cea870 (no uncommitted files), 23 options, printed contracts (62 derived, 4 unreached), program contract qubits, the gRunwayAdd side condition (5 at once). New paragraphs: what the seven new options do; how the listing is checked (compiler, then strict VM). The compiler's check lines and its root check (program + maintenance against capacity) are generated from `g3/compile.stdout` and `g3/report.json` | (3) |
| 3 | Table: removed the level-1 distance row (a factory internal) and the retry-risk and expected-time-with-retries rows; the comparison against 8 h removed (it includes the success factor), against 7 h kept (generated). New: the baseline machine table with the source of each field (per-tile figures × 12,276 tiles; routing = 6 rows × 198 × 1,568, `py:251`); the factory as a system service with a generated contract table from the machine file (CCZ 142,688, AutoCCZ 203,840, T ours = CCZ footprint; section-2 workspaces beside); the old baseline becomes the section-2 sensitivity point | (1) |
| 4.1 | Sizes now from this listing's terms (generated), with the previous listing's sizes labelled. T6: rounds inside a patch unrouted, routing size from the routebw_x0.5 point. T13: round 1,075 ns from the primitive times, no route. T14: adds our reading of the board as rates. T15, T19: history, sizes labelled previous listing. T16: measured from magic points with per-component deltas. T18: previous listing's size, not re-measured (min-arms). Evidence column cites gadgets | (5), (6) |
| 4.2 | Q5 rewritten: peak qubits now from the printed program contract and the VM (generated). Q6 rewritten: the printed contracts use at most 8 factories at once; all 28 fit at the CCZ workspace (17,826,565 qubits). The calculator's "26 fit" (19,538,821) gives every factory the AutoCCZ workspace, a calculator bound, so it is not reported as a gap | checked 2026-10-07 against admission.py:1014-1031; (1) |
| 4.3 | "Errors and success probability" removed. E1 (error budget at our duration, d = 31 to 33), E2 (retry risk), E3 (post-processing success), E5 (approximation error), E6 (distillation error), E7 (printed logical-noise term), E9 (retry term) deleted. E4 and E8 kept, renamed A1 and A2 under "Parameter points"; E8's sentence on the 0.99 bound removed | (2) |
| 4.4 | Removed "the approximation bound", "the topological error charged over every non-factory cell" and "a distillation error model and the retry accounting" | (2) |
| 5 | Program-level table, ratio decomposition, component table (from `fast_span --terms`, grouped by term shape, previous listing beside) and cause table all generated. New table: per-component change at every sweep point with evaluated terms. The remainder's split by component is an editor's note until the sweep is in | (5) |
| 6.1 | Dropped the "paper's optimizer re-run" columns (retry risk, other distances) and the gate-error-rate paragraph; the 1.175 µs row replaced by our 1,075 ns round (generated from the paper model: 5.20 h, 20.9 M qubits) | (2), (1) |
| 6.2 | Intro for the new sweep (23 options, derive-contracts, `sweep3.py` rule, section-2 point). Table generated with an "Evidence" column (VM strict verdict, or compiler-checked only, or compiler refusal). The idle paragraph rewritten: the calculator is re-run for this machine at every point (on the point's listing, else on the baseline listing, marked), "reservation only" replaces "VM rule only", and refusals by `reserve-maintenance` are listed. Old statement that `qubits` is not enforced removed. Readings rewritten with per-point placeholders and the previous listing's response beside; mechanism sentences that were specific to the old listing are editor's notes | (5), (3) |
| 6.3 | Generated: compiled response now beside the previous listing's (marked "active schedule only" where that listing's machine could not keep its data alive) and the gap range; the distance row says d = 27 is the paper's input | (5), (2) |
| 6.4 | Gate and readout rates stated for the script's board first (3.4 × 10⁷ per µs, 8.9 M readouts), the section-2 board in brackets; per-run syndrome volume generated; the machine-capacity paragraph rewritten for `paper_title.machine`; the bullet "the compile does not test the idle threshold" replaced (the compile now reserves the maintenance) | (1), (3) |
| 6.5 | States which numbers change: none in the hand floor (it always used the script's board). The caution about decoherence at a stretched cycle replaced by one sentence that leaves it to fault tolerance. New: the calculator's floor for our program on the baseline machine (3.86 h, bound by qubits). The compiled classical-bandwidth table generated; the refusal is now the maintenance reservation, not a factory request; the factory sentence uses the AutoCCZ contract (189,280 bits/µs), not a tile count | (1), (2), (5) |
| 6.6 | "What is modelled today: nothing" replaced: `decoder_window_rounds` = 10, `buffer_bits` in the maintenance contract, the VM and calculator features of 2026-10-02; syndrome window row uses 10 rounds; static memory generated (12.1 MB) | outdated text; owner decision 2026-10-06 |
| 6.7 | Gate-rate row updated (3.4 to 4.0 × 10¹³); the optimizer re-run at 49 to 71 µs (9.8 to 12.8 h) replaced by the design-held-fixed formula (16.7 to 23.2 h) | (2) |
| 6.8 | Now a history paragraph: the two passes, their table (labelled installed 2026-10-04 to 2026-10-07), the trip-order note pointing to the new C6 trips line; remaining compiler items generated | (6) |
| 7 | U1 VM verdict (generated); U2 contracts and peak qubits now printed and checked; U3 decided and implemented; U4 maintenance printed and deducted, still a reservation; U6 reworded without the retry term; U7 compiler from committed HEAD. New: U9 no VM route check yet (accepted, in the owner's gate), U10 R3 open and A not installed, U11 exact footprints not affordable at paper size (over 7.5 h and 18 GB) | (3), (4), (6) |
| 8 | New rows: baseline machine; factory description; removed error-rate content; optimizer figures; record causality; measured-services admission; the 1,175 ns round. Removed rows: the ledger's "15 expected failures" and the `1/16 − E − L` success row (error-rate content). Old rows kept, worded in the past tense where they described the previous listing | (1), (2) |
| 9 | New commands: `g3/run.py` (compile), `g3/vm_now.ps1` (VM), `sweep3/sweep3.py` and `go.ps1` (sweep), `report2/fill_report.py` (report, with `--install`); the previous listing's reproduction is referred to git history | (6) |

## Scripts

`make_tables.py` (rewritten; importable, `build()` returns every placeholder's value or None):
- reads the baseline from `g3/` (listing, `span.txt`, `report.json`, `compile.stdout`, `vm.json`), the sweep
  from `sweep3/<point>/done.json` (+ `span.txt`, `out.sysprog`, `stdout`), VM verdicts from
  `sweep3_vm/<point>.json`, the section-2 point from `sweep3/section2/`, admission results from `admission3/`,
  terms from `terms/`, and the previous sweep from `sweep_v2/` (comparison column only);
- round: `spec surfaceRound`'s runtime, else the maintenance contract's `round`, else the primitive times;
- per lookup addition: unchanged definition (the top-level `gModExpIdealLoaded` span in fast_span's per-call
  lines ÷ 506,616; the printed spec's runtime as a fallback);
- paper at this machine: unchanged formula (0.298379 × reaction + 2.062381 × round, in µs → hours);
- VM column: label from the verdict itself (`require_specs`, `exact_footprints`, `mode`), "bound equal" or the
  bound, peak qubits; refusals with their code; missing = "compiler-checked only";
- a point that compiles but fails a necessary idle row: "active schedule only", gaps "n/a";
- machine of a pending point: `sweep3.py`'s own `machine` rule, so the change column is right before compiling.

`fill_report.py` (rewritten): step 1 runs the idle-admission calculator for all 49 machines (about 40 s the
first time, cached by machine text, listing stamp and calculator version); step 2 runs `fast_span --terms` on
every compiled listing (about 8 s each, 3 at a time, cached); step 3 renders. `{{KEY}}` without a value prints
"pending"; `{{NOTE: ...}}` prints as an editor's note; an unknown key prints loudly and exits 1. Default output
`preview.md` and `sweep3_table.json` here; `--install` writes the report and
`GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json` to the Reports folder (not run).

`admission_shim.py` (new): the installed `scripts/machine_admission/admission.py` refuses the new listing
("no round helper contract matches `spec maintenance`") because it reads `service_window: a .. b ns` as a
symbolic field and skips every spec. The shim rewrites that field into two integers before the calculator's
parser and changes nothing else. Its baseline figures equal the compiler's root check exactly (6,683,072
gates, 9,493 decoders, 13,821,808 bits/µs, 27,643,616 qubits/µs). The proper fix belongs in admission.py (its
owner); the shim goes when that lands. This is why the idle column could be recomputed now instead of being
left as a placeholder.

## State at preview time (2026-10-07)

- Baseline (`g3`): compiled, 13.62 d, 2.285 s per lookup addition, round 1,075 ns, ratio 65; VM verdict empty
  (the walk was running).
- Sweep: 6 of 47 points refused by the compiler so far (`classbw_x0.1`, `decoders_x0.1`, `classbw_1GBps`,
  `classbw_10GBps`, `classbw_100GBps`, `pargates_x0.001`), 41 pending; `sweep3_vm/` does not exist yet;
  `section2` not compiled.
- Idle admission: computed for all 49 machines (most on the baseline listing): 18 points fail a necessary row,
  2 only the reservation (`ancbw_x0.5`, `board_half`).
- The preview has 59 pending placeholders and 9 editor's notes, each tied to a run that has not finished or a
  sentence about a mechanism that the sweep must confirm.

## Not done here

- Nothing was written under `FormalRV/`, nothing committed; the originals in the parent folder are unchanged.
- The VM sweep driver for `sweep3_vm/` is not part of this change (section 9 names only its output folder).
- Note for the template's writer: these two Markdown files were written as `.txt` and renamed, because this
  session's file tool refuses `.md` paths.

## 2026-10-08
| Where | Change | Source |
|---|---|---|
| 6.2 | expected-runs column (paper's law at each point's runtime and round) | make_tables.py expected_runs |
| 6.2, U12 | route latency is non-monotone because of the compiler's routing charge (summed trip peaks; inner loop charged 27x); route rows measure that model | sweep3/NOTE_route10_nonmonotone.md, hadamards_route_profile_*.json |
| 6.2 | refused points (declat_100000, paper_literal) written as refusals with their decoder demand | sweep3 done.json |
| 6.2 | one-factory mechanism confirmed (adder holds 4-8 -> 1; x2.05 / x4.10) | sweep3/factories_1/report.json |
| 5 | remainder split by component (1.375 s left + 0.30 s decoding as M) | the component table, magic_13500 and decbw_x10 deltas |
| 6.4 | active schedule's own peaks beside the maintenance (root check) | g3/report.json root_precheck |
| 7, U11 | VM walk not affordable: listing shape (check_frame on the serial fan-out arm), not strict mode; ~34 CPU-h extrapolated | strictprof/ |
