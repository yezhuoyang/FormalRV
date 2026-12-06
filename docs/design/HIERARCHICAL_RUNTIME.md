# Hierarchical runtime of a paper: how to audit one

The runtime table of a paper has five rows: the paper's own calculation, then the full QParam program,
the PPM program and the QEC program, each as the **longest path** of the complete compiled stage under
that layer's written primitive durations, then the System program's written deadline validated by
the VM. This guide is what a new paper needs. GE2021, Gidney2025 and CainXu2026 are complete examples
(`FormalRV/Audit/<Paper>/Resource/Runtime/`).

## What each row means

- **prog, PPM, QEC.** The longest path of the stage's dependency graph at the paper's input, with every
  primitive priced by the layer's `.services` file and conditional work reserved for every outcome. Lean:
  `FormalRV.Resource.Runtime.longestPath`, attained by the earliest-start schedule. There are no
  concurrency caps, factories or batches at these layers: those are System assumptions (owner rule
  2026-10-19).
- **System.** `D_sys`, the runtime field of the listing's written program contract
  (`derive-contracts`), validated by the VM in strict mode (`--require-specs`). Example:
  `FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/`.

The OCaml checker builds a start-time certificate of the whole stage unit by unit and checks every
start. The composition rules are proved in Lean (`FormalRV/Resource/Runtime/Compose.lean`):

- frontier composition without barriers, with per-record marks (`depsOK_append_frontier`);
- translation (`depsOK_shift`), renaming and merging records (`valid_of_rename`);
- cycle skipping (`iter_skip`).

That the stage's events are the ones the checker extracts is checked by OCaml, not by the kernel.

## Starting a new paper

Work top-down, one layer at a time, and explain each row before going lower:

1. **Find the stages.** The paper folder holds the authored `<Stem>.prog/` and the OCaml-generated
   `<Stem>.qppm/`, `<Stem>.qec/` and `<Stem>.sysprog/`. A layer whose stage is missing is a row with a
   blocker in the README and the Lean module. It is never filled with another code's stage or a
   stand-in.
2. **Program row.** Write the prog services (one per class of Toffoli, cited) and choose the timed
   macros. Then run `--hrs both`: it names any Toffoli no timed macro covers. Compare the row with the
   paper's estimate, and explain the difference before going on.
3. **PPM row, then QEC row.** Use the fixed service names below, valued from the paper's machine, or
   `OURS` where the paper is silent. Run `--hrs both`, then `pin`.
4. **Record it.** Update `HierarchicalRuntime.lean`, the Runtime README's table and its "why each row
   is what it is" section, and the ResourceVC entry (see Commands).

## Files a paper needs

All in `FormalRV/Audit/<Paper>/Resource/Runtime/`, one triple per stage `<stem>.<layer>` with
`<layer>` in `prog`, `qppm`, `qec`:

1. **`<stem>.<layer>.services`**: the layer's assumptions. The grammar is in the header of
   `compiler/analysis/system_sensitivity/hierarchical_runtime/runtime_spec.ml`: a tick, `service <name>
   <ns> ns`, and `assumption <name> source <citation> text ...`. Cite the paper's line for each value and
   write `OURS` where the paper states none. The service names are fixed per layer:
   - `prog`: any names, one per class of Toffoli, used by the `timed` lines below.
   - `qppm`: `joint_pauli_product_measurement`, `single_qubit_measurement`,
     `measured_outcome_reaction`, `ccz_state_preparation`, `t_state_preparation`,
     `y_state_preparation`, `rotation_t_step`.
   - `qec`: `syndrome_round`, `readout_round`, `decode_reaction`, `magic_state_production`.
2. **`<stem>.<layer>.runtime`**: the stage, its input, its services and its bound. It also says how the
   stage is planned, which is the paper's business and never in the tool:

   ```text
   runtime <stem>.<layer>
   layer <layer>
   program <stage path>
   inputs <inputs path>
   services <stem>.<layer>.services
   paper <id>                       the name reports use (default: the Audit folder)
   source <source .prog path>       the program whose Toffolis every layer must cover
   timed <macro> [<service>]        a source macro run as one unit at every layer;
                                    at the prog layer its Toffolis take <service>
   reserve <table>                  an input table reserved both ways (every entry taken)
   specialize <file>                `--specialize name=value` options fixing inputs
   decompose <gadget>               a gadget walked through its loops and calls from the start
   split <gadget> <depth>           its runs walked <depth> loop levels deep from the start
                                    (prog: depth 1; qppm: up to 16)
   walk <option>                    an opt-in rule of the walk (below); without one the
                                    walk is unchanged
   bound <ns> ns
   ```

   Five walk options are described here (2026-10-21, Beverland2022 and Pinnacle; `wide-inputs`
   2026-12-04; `one-record` 2026-12-05); `loop-runs` and `shared-calls` are under "Known limits". A
   spec without them walks as before. All but `free-table-indices` only add dependencies, so the
   result is still a checked upper bound of the stage's longest path:
   - `marks`: a unit's record marks join its wires as the reference of the lagging-wire rule.
     Use it for a frame-limited stage, whose Pauli-frame records run ahead of its wires (a
     Toffoli helper that corrects after its last measurement); without it no unit recurs.
   - `wide-parities` (all three layers; at the prog layer since 2026-12-04): a parity over more
     than 65,536 program records (source cells at the QEC layer) reads every program record at
     once (`Program_all`): the latest write of any of them, and every later program-record write
     waits for it. The cells of a relocated loop's frame count as program records here
     (`Longest_path.program_cell`), and the parity also reads the records its own unit wrote
     before it. A unit that writes a program record after such a read is refused.
   - `wide-inputs` (QEC stages): a merge whose family selects its members by host-input source
     cells (`mask=input`) reads every source cell at once (`Qec_all_sources`, as a wide parity)
     instead of the cells it names. A source cell written after such a merge or a wide parity in
     the same unit is then not refused but ordered after it: the write reads a record the latest
     wide event of the unit wrote, and each wide event reads the one before it. Both only add
     dependencies.
   - `free-table-indices` (read by the count walks: a PPM stage's census, checked against the
     walk's scheduled states, and `--expected-attempts`'): an index into an unavailable
     table keys nothing, since the table's value is unavailable at every index; a loop whose body
     reaches the index only through such a table is counted once and multiplied (Pinnacle's prime
     loop through `Pmod[prime]`: 21 seconds instead of more than 50 minutes).
   - `one-record <gadget>` (PPM stages, Jacinto2026): every source cell named inside the call
     subtree of `<gadget>` (the gadgets its calls reach) is one record, raw and settled
     (`Source_events.ppm_one_record`); a parity over such cells reads that record, and the
     subtree's formals place no record, so the planner keys its calls by their data alone. Before
     planning, `Qppm_plan.one_record_check` runs the program at the inputs and refuses unless no
     cell named under a call of `<gadget>` is named anywhere else: outside the subtree every trip
     and every undecided branch is taken, so each cell named there is its exact index; under each
     call, a loop of more than 64 trips is bound to the span of its trips, so the call's span holds
     every cell it names. Every record site counts: guards, measurement selectors and results,
     parity sources over their whole count, frame and rotation selectors. It also refuses a gadget
     of the subtree other than `<gadget>` that is called from outside it, an index the inputs do
     not give, an outside cell at or past the one record's index, and a subtree gadget named
     `program` (the program body's runs are "program#k"). The guard rule of every walk (below,
     "Everything cut out from under a guard") holds here too: a guard on the one record over a
     unit that writes it is refused (an adversarial review, 2026-12-05, built such a stage, which
     the write marks alone accepted at 820 ticks against a true 822). Then every
     access to a merged cell uses the one record, the merge is a renaming of records
     (`FormalRV.Resource.Runtime.valid_of_rename`), and the certificate is checked over the
     stage's dependencies with the added ones: the result is an upper bound of the stage's longest
     path. It is not always at or above the exact walk, which cuts the stage otherwise (see
     "Known limits").

   Choose as timed macros the paper's arithmetic primitives: adders, lookups, power products. Every
   Toffoli of the source must lie in a timed macro; the prog run refuses uncovered Toffolis, and the QEC
   run compares its CCZ requests with the source census. Gadgets that call timed macros are walked
   through their loops and calls. A unit too large for one event list is cut further, automatically:
   a run of statements walks one more loop level, and a QEC gadget with calls inside that is large and
   extracted for many arguments is walked through its calls. Each such cut restarts the plan; where a
   gadget is known to be too large (an inverse QFT over the whole exponent register), `decompose`
   names it and `split` the loop depth of its runs, and the plan starts with them cut. Finer units
   keep every dependency: a source cell is the program's cell in every unit, and a unit cut out from
   under a guard waits for the guard's records. Two cuts of one stage can still differ (by a few
   parts in ten thousand on the Alice & Bob stages), because four rules of the walk add
   dependencies by an amount that depends on the cut; each cut's row is an upper bound of the
   stage's longest path. A gadget that calls itself can be walked through its calls only if no
   record of its frame is used on both sides of that call: a stage that has such a record is
   refused, with the gadget, the record and the two runs of statements named, and the gadget is
   then kept as one unit or the stage changed ("Known limits", the entry of 2026-11-17).
   Decomposing a timed macro at the PPM
   and QEC layers keeps it timed at the prog layer, where its Toffolis need their service: the
   textbook program's `!ctl!cAddModN` is one unit there, and at the PPM and QEC layers its pieces are
   (the adders do not depend on the multiplier bit that controls the addition, so one unit serves
   every bit, where the whole addition is a unit per bit).

   A walked call may be placed by a shift (`@ shift(m)` in a PPM program): as in the prog planner,
   the walked gadgets take an extra formal `__off`, the program's is 0, a walked call passes its
   caller's plus its shift, and every unit inside is extracted in place and moved by it. In a QEC
   unit a variable in the index or bound of a known table's read (`tablemax(synthAnc, n + 2)`) is
   keyed: bound to the relocation base it would read past the table.

   A source program written with `ctrl` blocks (the textbook circuit's controlled multiplications) is
   read as the compiler reads it: control elimination turns each controlled call into a call of a
   `!ctl!` gadget whose body carries the extra control, so the census, the prog row and the timed
   names are those of the compiled gadgets (`timed !ctl!cAddModN`). A call argument whose value does
   not fit the machine integers (a 2048-bit constant `2^j a mod N`) is withheld from the unit key, as an
   unknown input is.
3. **`HierarchicalRuntime.lean`**: copy CainXu2026's and change its namespace, paths and assumption
   theorems. `bounds` pins the bounds, and `gaps` the exact ratios between rows; for the paper's
   calculation and the System row, add `paperNs` and `systemNs` as in GE2021. Import it from
   `FormalRV/Targets/<Paper>.lean`, and check it with `lake env lean <module>`.
4. **`README.md`**: the table, what each row rests on, and why each gap is what it is (below).

Reports go to `Resource/Reports/HierarchicalRuntime/<stem>.<layer>.json`.

## Commands

Build from a clean archive of a commit when the shared tree has other sessions' changes. A report
records the revision, the uncommitted files it saw and the executable's MD5. The installed reports
were built with OCaml 5.3.0, the opam switch's `dune` first on `PATH` (`compiler/README.md`):

```text
git archive <rev> compiler ftq_vm | tar -x -C <dir>
dune build --root <dir>/compiler analysis/system_sensitivity/export_hierarchy.exe
```

From the repository root:

```text
export_hierarchy.exe --hrs both  <Runtime/stem.layer.runtime> . <Reports/HierarchicalRuntime/stem.layer.json> <cert>
export_hierarchy.exe --hrs pin   <Runtime/stem.layer.runtime> . <the same report> <cert>
```

- **`both`** plans the stage once, generates the certificate, checks it with a fresh checker, and writes
  one report: the check, with the generation's figures under `generation`. With
  `FORMALRV_HRS_CHECK_BESIDE=1` the checker walks in a second domain beside the generation, taking each
  unit's certificate as the generator stores it; after the generation the driver compares every
  certificate the check took with the stored file. One walk's time instead of two, one more core, and
  the report's engine says `check_beside_generation`.
- **`pin`** writes the checked runtime as the stage's bound and settles the report.
- **`settle`** compares a bound written by hand, without a walk.
- **`generate` and `check`** run the two halves apart. `check` reuses the plan cached beside the
  certificate (`<cert>.plan`, keyed by the executable, program, services and inputs), so a check after
  an interruption skips planning. `FORMALRV_HRS_PLAN_CACHE=0` neither reads nor writes that cache:
  writing it marshals the whole plan, which for millions of units costs gigabytes outside the heap
  (`both` plans the check afresh and does not need it).

Keep certificates and plan caches outside the repository: they are regenerated by `generate`.

Then update `bounds` and `gaps` in the Lean module and the README's table. For the paper's table in
ResourceVC: give the paper an entry in `figures/hierarchical_runtime.json` (`formalrv_folder`, `stem`,
`unit` and the baseline row), then run `generate_system_sensitivity.py --sync-hierarchical-runtime
<FormalRV root>` and `--hierarchical-runtime`.

## Expected attempts at every row

The shot count is proved at the `.qppm` layer. The `.qppm` prints its shots line,
`E[N] <= 1/(exp(-Λ)·b)`, with `Λ` over its own locations at the paper's published rates: its printed
counts `N_L` and `N_T`, and its idle locations `N_I = V`, one logical carrier for one round. The
layers below are assumed to realise these rates (owner rule, 2026-10-20). They supply only the time
of an attempt, which fixes `V`:

- **Every row.** The `.qppm`'s printed counts, and every logical qubit of the program for the row's
  runtime, in rounds of the paper's code cycle (the QEC services' `syndrome_round`). The qubits are
  the blocks the QEC program assigns them to, each at its code's rate.
- **The PPM row**, the `.qppm`'s own schedule, also charges each fresh PPM qubit for its lifetime in
  the certificate (`result.local_wire_lifetime` of the PPM report). Below it their realisation
  changes, and they are not charged.
- **A row's expected time** is its attempts times its runtime; the System row uses `D_sys`.
- **A layer without an established report** (missing, or a report whose status is not
  `ESTABLISHED`) is given as `NOT_ESTABLISHED` with the report's blocker, as the System row is; the
  rows above it stand (2026-10-21).

```text
export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/<Paper>/Resource/Runtime/<stem> ...
```

A new paper also needs its published rates in `Shot_count.of_paper`, transcribed from the paper's
`Semantic/Compilation/StochasticSuccess.lean`. That module's budget theorem states the same
locations for the headline row. Its Toffoli construction is checked against the `.qppm`: one
CCZ-type state per source Toffoli, Jones' four `|T>` states, or seven `|T>` states (the textbook
`.qppm` keeps its Cuccaro bodies; its QEC stage then takes one AutoCCZ state, but the shot count is
the `.qppm`'s, so each Toffoli is charged seven `|T>` states).

**A paper without a proved source success** (Beverland2022, Pinnacle, 2026-10-21). Its rates name the
reason (`assumed_source`) and use the paper's own algorithm success as `source_success`:

- The rows that rest on it (source, synthesis, `.qppm` counts and every layer row) are reported as
  `CONDITIONAL`, with the assumption written beside them.
- Where no Lean theorem bounds the synthesis error at the point, `per_request_error` prices it:
  2·10⁻⁹ per synthesized rotation request (`CliffordTSpec.ctEps_le`) times the requests the `.qppm`
  makes there.
- A paper that states only a budget (Beverland's ε = 1/3) writes it as its error rounded up to a
  multiple of the budget (`reported 2/3 rounding error up 1/3`).
- A layer whose report is missing or not established is a blocked row; the other rows are still
  computed.

## Budgets from the audited papers

| Stage | Wall time (generate + check) | Peak memory |
|---|---:|---:|
| GE2021 prog / PPM / QEC | 11 min / 38 min / about 50 min | 3.5 / 4.1 / 9.6 GB |
| Gidney2025 prog / PPM / QEC | 6 s / 2 min / 17 s | 0.0 / 1.0 / 0.3 GB |
| CainXu2026 prog / PPM / QEC | 1.9 h / about 1.5 h / 34 min | 7.4 / 11.8 / below 5 GB |
| Zhou2025 prog / PPM / QEC | 9 min / 58 min / 1.4 h | 3.0 / 12.0 / 6.0 GB |
| Jacinto2026 prog / PPM / QEC | 1.0 h / 13 min (`walk one-record`) / 11.9 h (checked beside) | 3.4 / 3.9 / 5.9 GB |

Run the large stages one at a time, and stop a run when free memory falls below about 8 GB. Other
workloads on the machine can take memory mid-run. A stopped run loses its walk, but `check` reuses its
plan cache.

## Explaining every row (owner, 2026-10-20)

A row is reported with the mechanism that produces it and the evidence for it. The pattern across the
three papers is general:

- **The paper's estimate.** It counts the expensive operation (Toffolis or magic states) and multiplies
  by its duration. Everything else is assumed free, needing no coordination, and running in that
  operation's shadow. Counts compose, so they are right for volume; runtime is a critical path under
  contention.
- **The prog row** usually agrees with the paper, or is below it.
- **The PPM row** prices the operations the count left free: table-controlled writes and fanouts
  become joint measurements that share a control qubit.
- **The QEC row** can be lower than PPM, when surgery merges fan out to many targets. It can also be
  much higher when logical qubits share code blocks: a block takes part in one operation at a time,
  as in CainXu2026's 43 LP24 blocks.
- **The System row** adds contention for routing, factories and decoders.

Diagnostics that support an explanation:

- **`--hrs busy <cert>.plan`:** each program wire's busy time, through every loop and call. The busiest
  wire is a lower bound on the longest path. When the total busy time of all wires approaches the
  longest path, the stage is effectively serial.
- **`--hrs count <cert>.plan`:** unit applications and the largest repeated bodies.
- **`FORMALRV_HRS_PLAN_ONLY=1`:** stops after planning and prints the plan's record statistics.
- **`FORMALRV_HRS_TRACE=1`:** prints a line per unit form.

## Records

Units are composed by per-record marks: a unit waits only for the earlier accesses of the records it
touches. Each layer names its records (`hierarchical_runtime/layer_runtime.ml`):

- a record of the program: a source cell is named by its index in the program's register, whatever
  unit names it;
- a source cell of a relocated loop, where the cell moves with the trip: a record of the loop's
  frame, named by the cell of the first trip and fresh at each trip;
- the Pauli frame of a program wire, moved with the wire;
- a record of a walked gadget's call frame, fresh at each call;
- a run of consecutive outcomes of that frame, taken as one (PPM);
- bits of a QEC outcome band, whose every write is a fresh value.

Naming records alike only adds dependencies.

Records that order nothing are dropped before the walk:

- a record no unit writes;
- a band write no band read overlaps;
- a band read no band write overlaps.

Four cases are refused, because nothing would order them. If a new paper's stage meets one, the
error names the unit:

- a QEC decode of bits an earlier unit wrote;
- a logical ancilla allocated in one unit and used in another;
- a unit, cut out from under a guard, that writes a record the guard reads;
- a record of the frame of a gadget that is walked through its calls, used on both sides of a call
  the gadget makes of itself, one of the two uses a write (for a band: written before the call and
  read after it; for a guard: on a record written before the call, with the call under it or before
  it). The call starts the frame afresh, so the later use would not wait for the earlier one. The
  error names the gadget, the record and the two runs of statements with their text
  (`Longest_path.check_frames`).

## Known limits (2026-10-21, Zhou2025 and Jacinto2026)

- **Fixed on 2026-12-04: a parity over a million records at the corrected planner.** Pinnacle's
  tail phase-up decides each table phase from a parity of P·D = 958,720 accumulator records whose
  indices move with the prime loop. With `wide-parities` such a parity used to stop every relocated
  loop from being relocated, so the prime loop was planned trip by trip and each prime's cells were
  named apart (more than 17 GB on the 24 GB machine). Now the parity reads `Program_all`, whose
  marks join those of the frame cells of relocated loops, the loops stay relocated, and the PPM
  and QEC rows plan in 1.1 and 13 GB (`runtime_cases`: each wide case equals the calls written out
  and the cells read one by one). An adversarial review of the change found five cases where a
  wide parity ended below the exact longest path, three of them already in the planner before it
  (a store before a wide parity in one unit; the unit and shared-call memo keys, which left out
  `Program_all`'s write mark); all are fixed and are cases of `runtime_cases`. Stages that name no
  wide parity give byte-identical certificates. The program row needs `wide-parities` too, which
  the prog layer now has: named one by one, its parities would name up to 6·10¹⁰ records. With
  it the program row plans in 14 CPU-s (7,867 instances) and equals its value of before the fix.
- **A lookup's masks overlap its outputs, CainXu2026's QEC stage (2026-12-04, `wide-inputs`).**
  The coherent lookup segments (`decodedQROMSegCoh`) read 2^d·W = 2,097,152 mask cells a placement
  at `c[rv_srcbase + l·W + ..]` (window 0: cells [0, 2²¹)) and write their outputs at `c[cb + i]`,
  `cb = ctrlWire + 1 = 57,865`, inside window 0's masks. The overlap is in the stage: the masks are
  host-input cells of the source register C, the same cells `source c[i] <-` writes, and
  `rv_srcbase` advances per window and multiplication, so the mask bands cover [0, about 10¹²).
  Named one by one, the cells collide in one unit, and the corrected planner extracts the unit at
  its own indices at every one of its 506,616 placements and stops relocating the loops around it,
  up to 10¹² records. With `walk wide-inputs` the masks are read as every source cell at once, so
  no unit names a mask cell and the loops stay relocated. On a cut of the real stage
  (numMults = 1, numWinMul = 2) the wide walk equals the exact one, 8,770,101,861,000,000 ns, in
  278 instead of 534 CPU-s and 1.9 instead of 5.7 GB. The certificate is checked over the stage's
  dependencies with the added ones, whose longest path is at least the stage's, so the row is still
  an upper bound. It is not always at or above the walk without the option: a wire that the added
  dependencies delay into the top cluster of a unit's entries lowers the lagging-wire floor
  (`Longest_path.gap_floor_of`) of the wires below it, and an adversarial review (2026-12-04) built
  a stage whose wide walk is 5,798 ticks against 5,900 without the option, both above its longest
  path; `wide-parities` behaves the same. `runtime_cases` compares the two walks on stores of a
  selection cell before, after and between entries and on the loop pattern of the stage (looped,
  unrolled, timed), and catches the removal of the wide read, of the ordering of a later store and
  of the chaining of wide events. Stages that do not name the option give byte-identical
  certificates. The full QEC row with the option plans in 1,974 CPU-s below 5 GB and equals its
  value of before the fix, 3,795,181,144,287,000,000 ns.
- **Jacinto2026's PPM walk (2026-12-04).** With the corrected planner the stage plans to 101,410
  unit instances (18,976 before) and its shared calls are rarely found again. The walk kept the
  wires and records of every shared call and loop body it met (`Longest_path.shared_contents`,
  `plan_contents`); they are now a cache bounded by `FORMALRV_HRS_CONTENTS_INTS` words (default
  2·10⁸), computed afresh past it, the same. The plan itself holds about 7 GB of heap after
  planning (a heap profile, `SYSC_MEMPROF=FILE[:RATE]`, `SYSC_MEMPROF_EVERY` seconds).
  With every cell its own record the row does not finish on a 32 GB machine: each lookup–add–
  unlookup step names its own cells through the placed formals of its calls, so the planner keys
  3.83·10⁶ distinct shared calls and the walk ran at a rate of about nine days within 12 GB. With
  `walk one-record jcMultiplication` (2026-12-05) the cells of the 606 multiplications are one
  record (13 gadgets; the check compares 3,024,798 cell indices named outside, the exponent bits
  and the coset initialization, with the spans of the 606 calls, the last of which ends where the
  exponent bits begin) and the stage plans to 10,783 instances. The merge changes the row in two
  ways, measured on three cuts of the stage (jL = 25, 100 and 300 with 2, 2 and 6 exponent windows;
  every cut keeps the stage's record layout):

  | Cut | Exact walk (ns) | Merged, its own cut | Merged, the exact walk's cut |
  |---|---:|---:|---:|
  | small | 9,170,849,483,000 | −0.0315% | +0.0068% |
  | medium | 35,987,290,553,000 | −0.0322% | +0.0069% |
  | large | 250,514,020,519,000 | −0.0317% | +0.0069% |

  On the exact walk's cut (planned as without the option, the cells merged in extraction) the
  merge only adds dependencies and the row rises a little. With the option the planner also cuts
  the stage otherwise (no formal of the subtree places a record, so loops are relocated and calls
  shared differently), and the walk is not monotone across cuts (the lagging-wire rule, the entry of 2026-11-17),
  so the row falls by about three parts in ten thousand. Both are upper bounds of the stage's
  longest path; neither is claimed to be at or above the exact walk. The merged cuts take 1.3 to
  2 minutes where the exact walks take 2.5, 10 and 64. The PPM row with the option is
  149,859,779,258,926,000 ns (728 CPU-s for generation and check, a working set of 3.9 GB),
  0.0070% above the row of the planner of before 2026-11-17.
- **Fixed on 2026-11-17: a finer cut lost dependencies.** A row could be below the stage's longest
  path, by an amount that depended on how the stage was cut into units. Two causes, at all three
  layers, each reproduced on a stage of a few statements (`runtime_cases`):
  - *A source cell lost its identity across units.* A variable that only places records was bound
    to one base in every unit, so a cell stored in a gadget through its formal and read by its
    caller was two records and the read did not wait for the store.
  - *A unit called under a guard did not wait for the guard's record.* A guard around a call or a
    walked loop was an envelope with no read.

  What the planner does now, with no walk option:
  - **A source cell is the program's cell in every unit.** A unit is still extracted once: each
    variable that only places its cells stands at one base, and the extractor reads every cell
    index as a sum over those placements (`Source_events.Moved`: a number plus a whole multiple of
    each placement, exact where the differences inside it do not truncate, which is checked at each
    call). The walk gives the unit the value of each placement at the call
    (`Layer_walk.Computed_placed`), and the instance's cells are the program's
    (`Layer_runtime.place`). Two calls of a gadget on other cells share its form, its certificates
    and its memo; they are two instances. A variable an index reads otherwise (in a product of two
    variables, a power, a quotient) is keyed by its value, like a variable that decides events
    (`Unit_keys.rigid_vars`). A unit two of whose cells are one program cell at some call is
    extracted at its own indices instead.
  - **A loop whose trips have their own cells keeps them in a frame of its own.** Where the
    placement of a loop's cells moves with the trip by a fixed slope (`Layer_walk`, `slope`: sums,
    differences that keep one sign over the trips, products by a value that does not move), the
    loop is a relocated loop: its units get each placement at the first trip, whatever the trip,
    and its moving cells are records of the loop's frame, named by the cell of the first trip and
    fresh at each trip (`Longest_path.loop_scope`). The loop is planned once when its body does the
    same work every trip, as before, and trip by trip otherwise; either way the records of the
    stage do not grow with the trips (GE2021's program stage has 2.6·10⁶ cells in its loop's
    frame; named by their own index, the cells of all its trips did not fit 16 GB).

    Relocated loops nest. A unit inside several gets each placement at the first trip of all of
    them, with a slope for each loop it moves with, and a cell is a record of the frame of the
    innermost loop it moves with. Inside a relocated loop that is walked trip by trip nothing is
    planned again for a trip that differs only in where its cells are: a loop met again at another
    trip of the loops around it is the same loop (one number for one body, the same loops around,
    the same trips, and the same first-trip values and slopes of the names that place its cells),
    and a call whose formal only places cells is keyed by the formal's value at the first trips
    and its slopes, so it is computed at one trip and found again at the others. GE2021's PPM
    stage is planned so: the loop over its multiplications is walked trip by trip (each copies
    another window of the exponent), the two loops over the windows of a multiplication are one
    loop each at every multiplication, and the lookup, walked through its tree with a call and a
    cell a node, is computed once for each of the two.

    That is exact when the cells a moved cell stands for (the cell of the first trips plus each
    loop's slope times its trip) are distinct at distinct trips and are cells of no other name of
    the plan. `Layer_runtime.verify_cells` checks it over the whole plan, class by class (a class:
    the cells of one loop that move with it and with the loops around it by the same slopes): a
    cell moves with every relocated loop around the innermost one it moves with; no two cells of
    a class with no loop inside are a multiple of the slope apart within the trips' reach; one
    trip of a class with loops inside is narrower than its slope; the ranges that classes side by
    side sweep over their trips do not meet; and no cell named by its index, nor a class's own
    cell, is a cell of a class inside it (found exactly, by taking the cell to its trip). A loop
    whose plan runs twice at the same trips of the loops around it (in a loop walked once that
    does not move it, in a call found again, or met again on the same placements) runs on the
    same cells and fails as well. A loop that fails is planned again as any other loop, every
    cell named by its own index. A descending or parallel loop is not relocated. A wide parity
    (`walk wide-parities`) names no cell, so it does not stop a loop from being relocated: it
    reads `Program_all`, whose marks join those of the loops' frame cells.
  - **Everything cut out from under a guard waits for the guard's records.** The guard is a unit of
    its own (an empty frame under the guard), charged in the plan as the first part of an envelope;
    every unit under it starts no earlier than the latest write of the guard's records (its wires,
    its fresh wires and its events on no wire), and the records' access marks rise to the latest
    finish under the guard: what the events of one run under that guard do. That reads the guard
    once, at its latest write, while each event under a guard reads the guard's records
    (`Source_events`: `Cond` adds the guard's site to the reads of every event under it), so a unit
    under a guard that writes a record the guard reads is refused, before the walk, by the records
    it names (`Longest_path.guard_writes`, in every walk of every layer): one of the guard's own; a
    run or a band of the same frame register whose interval meets one of the guard's; any program
    record when the guard reads `Program_all`, and `Program_all` when it reads a program cell. A
    shared call's body is looked through once for each set of guard records around it and a loop's
    body once, for all its trips. The walk's own test compares write marks, which a zero-duration
    write raised onto the guard's latest write leaves equal; an adversarial review (2026-12-05)
    built stages accepted below their longest paths that way, which the rule refuses (runtime_cases:
    22 against 21, and a guard on the run m[0, 1) over a unit writing m[0] in its run m[0, 2), 23
    against 22). Every installed stage with a report passes the rule (planned through it, 38
    stages); CainXuFixedSmallerCode's QEC stage, which has no report, plans past 17 GB.

  Measured (generation and check, the bound in ns):

  | Stage | Before | After | | Time, footprint |
  |---|---:|---:|---:|---|
  | `AliceBob.prog` | 17,553,230,730,000 | 18,753,241,878,000 | +6.84% | 3 s, 0.2 GB |
  | `AliceBob.qppm` | 96,736,099,630,000 | 98,920,823,407,000 | +2.26% | 94 s, 0.6 GB |
  | `AliceBob.qec` | 49,734,322,623,000 | 50,216,930,236,000 | +0.97% | 8 s, 0.4 GB |
  | `AliceBobLdpc.prog` | 17,553,230,730,000 | 18,753,241,878,000 | +6.84% | 4 s, 0.2 GB |
  | `AliceBobLdpc.qppm` | 101,163,793,708,000 | 103,478,972,103,000 | +2.29% | 89 s, 0.6 GB |
  | `AliceBobLdpc.qec` | 113,394,521,225,000 | 113,394,521,225,000 | none | 141 s, 10.5 GB |
  | `Gidney2025.prog` | 13,027,321,700,000 | 14,359,549,500,000 | +10.23% | 4 s, 0.2 GB |
  | `Gidney2025.qppm` | 143,089,270,790,000 | 146,579,474,063,000 | +2.44% | 102 s, 1.2 GB |
  | `Gidney2025.qec` | 159,627,796,987,000 | 168,614,597,037,000 | +5.63% | 31 s, 0.8 GB |
  | `GE2021.prog` | 17,936,222,975,500 | 17,936,222,975,500 | none | 195 s, 2.8 GB |
  | `GE2021.qppm` | 57,564,323,388,377,000 | 57,601,240,479,443,000 | +0.064% | 712 s, 3.9 GB |
  | `GE2021.qec` | 94,178,989,472,000 | 94,178,989,472,000 | none | 769 s, 8.4 GB |

  `AliceBobLdpc.qec` does not change: its plan has whole gadgets as units (its `timed` lines name no
  gadget of the stage), with no guard cut and no cell crossing two units. Units recur as before:
  the forms are those of before with the guards' own units (Gidney2025's QEC stage: 99 where it
  had 95; GE2021's program stage: 27 and 27), and a form has one instance a placement
  (Gidney2025's QEC stage: 3.0·10⁶ unit applications where it had 1.7·10⁶; GE2021's program stage:
  7,102 instances where it had 5,656, and 2.0·10⁶ applications as before). GE2021's three stages
  have three relocated loops each and none planned again; at the PPM layer they are the loop over
  the multiplications and, inside it, the two loops over the windows of a multiplication, with
  12,210 instances and 2.1·10⁶ applications (5.2·10⁵ calls computed, the lookup's tree twice); the
  QEC layer has 10,124 and 3.6·10⁶. In the Alice & Bob and Gidney2025 stages a loop first planned
  as a relocated loop and found to share a cell with something else (six loops a stage and seven
  in Gidney2025's QEC stage, `gLoop1:j` and `gQftMeasure:u` among them) is planned again as any
  other, which is where the planning time goes: each such finding plans the stage again, and the
  instances of the plans given up stay (Gidney2025's QEC stage has 226,395 instances).

  Rows computed before this fix are to be computed again. Of the rows above, the six of the Alice &
  Bob audit are installed and `GE2021.qec` stands as installed (its row does not change); the
  others are measurements against the bounds installed before the fix.

  **What still depends on the cut, upward only.** After the fix no cut drops a dependency (the one
  plan that would, a record of a frame used on both sides of a gadget's call of itself, is
  refused: below); four rules add some, by an amount that depends on the cut, each pinned by a
  case in the tests:
  - *The blocks of a magic request* (`Source_events.qec_extract`): beyond the blocks of the events
    on its state's blocks, a request waits for the blocks of every event of its unit that reads,
    through any chain of records, what those events wrote. The reach ends with the unit, so a
    coarser cut gives more.
  - *An unavailable formal of a walked gadget* (the planners): unavailable at one call, it is
    unavailable at every call and its units reserve what it decides; the gadget as one unit is
    keyed call by call. A finer cut gives more.
  - *The lagging-wire rule* (`Longest_path.apply`): a wire that enters a unit earlier than the
    others by more than the unit's length starts late, and leaves the unit later than its events
    need. It depends on the units' lengths.
  - *The frame of a gadget that calls itself* (`Longest_path`, `enter_scope`): a gadget walked
    through its calls has one frame, started afresh at each call of it, also at a call it makes
    of itself. After that call the outer call's records are the inner call's of the same name, so
    a write of one waits for the inner call's accesses. A lookup's tree of depth two whose nodes
    measure into one record takes 32 ns as a unit and 43 walked through its calls. The lookup of
    GE2021's PPM stage is walked so (`unaryQROMSegCoh` is larger than one unit).

  On two steps of Alice & Bob's phaseup loop (`gLoop4Step`, the constant given every bit so that
  the second rule reserves nothing more), four cuts (one unit, a unit a step, the steps walked, the
  timed macros) give 23,501, 23,501, 23,444 and 23,444 µs; with the first rule switched off in a
  scratch build 23,407, 23,407, 23,444 and 23,444; with the first and the third off, 23,407 in every
  cut. Before the fix the walked cuts of one step gave 11,438 and 11,439 µs where one unit gives
  11,685; they give 11,638 and 11,737 now.

  **A record of a frame on both sides of a call of the gadget itself is refused.** In a gadget
  that calls itself and is walked through its calls, a record that the outer call writes before
  the inner call and reads after it would lose its write when the inner call starts the frame
  afresh, and the read would not wait for it: a stage of a few statements (a measurement into
  `m[0]`, the call, a frame under `m[0]`, a measurement of the framed qubit; the inner call
  measures another qubit into another record) takes 21 ns as a unit and would take 11 walked
  through its calls. `Longest_path.check_frames` refuses such a plan before the walk, in the
  generation and in the check alike (both come through `Longest_path.run`; a planning run with
  `FORMALRV_HRS_PLAN_ONLY=1` ends with it).

  What is shown for a plan that is accepted: for every call of the plan whose own units use
  records of a frame and which holds, at any depth, a call that starts that frame afresh, no two
  uses of one record of the frame by the call's own units, at least one of them a write, lie on
  the two sides of such a call (the plan is followed in the order of the walk, a loop's body three
  times). A record is what it is to the walk: two runs of outcomes of one register that meet are
  one record, written when any outcome of the run is; of a band only a write before the call and
  a read after it count (a band's write waits for nothing); a guard on a record the call wrote is
  a read of it by whatever is under the guard. That excludes the loss because nothing else of a
  frame makes a unit wait: a read waits for the record's write mark, a write for its access mark,
  a unit under a guard for the guard record's write mark. Every mark a unit waits for on account
  of an earlier unit of its own call was then raised after the last fresh start of the frame
  before the unit, and is there when the unit is walked. What the frame holds beside that after
  an inner call, the inner call's records of the same names, only adds dependencies (the fourth
  rule above), so the refusal does not fire for a record used on one side of the call only.

  What is not told apart is refused. A call found again in the walk's memo does not start the
  frame afresh, which is not known before the walk: every call inside counts as a fresh start. A
  run of outcomes counts as written when one of its outcomes is: a stage that reads an outcome
  nothing writes on both sides of the call, in one run with an outcome that is written, is
  refused though the two reads order nothing.

  The refusal names the gadget, the record, the two runs of statements with their text and the
  two ways out: keep the gadget one unit (it is walked through its calls when `decompose` names
  it or when it is larger than one unit), or change the stage so that no record of the gadget is
  used on both sides of its call of itself. At the QEC layer a walked gadget's calls are shared
  plans only under `walk shared-calls`; without it the gadget has one frame for the whole stage,
  nothing is started afresh and nothing is refused.

  The stages with a gadget that calls itself are the stages with a lookup's tree. The ten of them
  that have a `.runtime` file are accepted, each planned under its file with the check at the end
  of the planning:

  | Stage | Gadget | Walked through its calls | The check |
  |---|---|---|---|
  | `GE2021.qppm` | `unaryQROMSegCoh` | yes (larger than one unit) | accepted, 2,046 calls |
  | `Beverland2022.qppm` | `unaryQROMSegCoh` | yes (larger than one unit) | accepted, 2,046 calls |
  | `Jacinto2026.qppm` | `jcQROM` | yes (larger than one unit) | accepted, 2,545,152 calls |
  | `GE2021Fixed.qppm`, `Zhou2025.qppm` | `unaryQROMSegCoh` | no, one unit | no frame is started afresh |
  | `Jacinto2026.qec` | `jcQROM` | yes; its calls are not shared plans | no frame is started afresh |
  | `GE2021.qec`, `GE2021Fixed.qec`, `Beverland2022.qec`, `Zhou2025.qec` | `unaryQROMSegCoh` | no, one unit | no frame is started afresh |

  The other stages of the repository with such a gadget have no `.runtime` file and are not
  walked: `IonQ.qppm` (`iqQrom1`, `iqQrom2`), the two copies of GE2021's QEC stage under
  `Audit/Resource/PaperInputs`, and four PPM and fourteen QEC stages of `FormalRV/Examples`. Read
  by the index of each record as written, none uses a record on both sides of its gadget's call
  of itself.

  The Alice & Bob stages with whole gadgets as units (their `timed` lines removed) against the rows
  as written: `AliceBob.qppm` 98,585,054,505,000 ns (the row as written is 0.34% above),
  `AliceBobLdpc.qppm` 103,127,569,181,000 (0.34% above), `AliceBob.qec` 50,207,550,852,000 (0.019%
  above); `AliceBobLdpc.qec` with its 17 clones as timed macros gives 113,396,900,315,000 (0.0021%
  above its row). Before the fix the finer cut was the lower one, by 1.8% (`AliceBobLdpc.qppm`),
  0.94% (`AliceBob.qec`) and 6.0% (`AliceBobLdpc.qec` with its clones timed).

- **Pauli-frame writes are ordered.** A write of a wire's frame waits for the frame's earlier accesses.
  Frame updates commute, so two writes need no order, only a read after them. Where every unit of a
  long run writes the frame of every register wire (GE2021's masked constant preparation and adder
  pieces at Zhou2025's 22 runway pieces), the frame marks run ahead of the wires by a distance that
  grows each unit: no unit key recurs, and Zhou2025's PPM walk (8.2·10⁶ units) reuses none without
  `walk marks`; with it the keys recur (Zhou2025's PPM row: 3,461 s, 12 GB). A row computed under
  this model still includes the order of frame writes, which commuting updates do not need.
- **Per-cell frame loops at the QEC layer.** A QEC lookup leaf writes its table entry by one fused
  merge and then updates the frame of each target wire in a loop; without `walk loop-runs` each trip
  is a unit (Jacinto2026: about 2·10⁶ units per lookup–add–unlookup step, 1.4·10¹² in all). With it
  the loop joins its run: Jacinto2026's one-window point gives the same longest path with 420 times
  fewer units.
- **Memory of large PPM walks.** Jacinto2026's PPM plan has 2.06·10⁹ unit applications. Its walk
  reused units, but the shared-call memo kept a few lookup-wide entries for every call (18.8 GB at
  2.8·10⁵ units). With the memo bounded in total (`FORMALRV_HRS_SHARED_MEMO_INTS`) the walk takes
  10.5 GB and 5.4 hours a pass (2026-10-22).
- **The walker's cost per unit (2026-10-21).** A unit applied from the memo costs work in its wires and
  records; a lookup leaf has thousands of each. `apply` no longer sorts the entry frontier (the
  lagging-wire floor is found in linear time from buckets of width `a`, checked against the sorting
  definition in `runtime_cases`), and a memo hit builds no array: the frontier, the raised marks and
  the key are computed where used and compared in place, since fresh arrays of that size go to the
  major heap and every array store on OCaml 5 carries a barrier. Jacinto2026's one-window QEC point:
  the same longest path, its walk 139 s against 433 s. The keys of loop bodies and shared calls are
  computed and compared the same way (a PPM walk spent most of its time collecting the key arrays and
  mark pairs it built for every call).
- **Fixed on 2026-10-23: QEC data blocks are the program's.** The QEC planner bound every `rv_*`
  formal to the relocation base 65,536, the data base `rv_database` included. A data block is named
  by its address, so a gadget's blocks `LogicData[rv_database + k]` were never the blocks the
  program body names directly (an exponent qubit's `LogicData[j]`; GE2021's main names
  `LogicData[ctrl]`, Gidney2025's twelve `LogicData[b + expBase]`, CainXu2026's three), and a
  gadget's blocks at two data bases were one wire. The first loses dependencies, the second adds
  false ones. `rv_database` is now keyed by its value (`runtime_cases`: a unit called at data base 5
  is keyed by 5). Gidney2025's QEC row at the same revision otherwise: 30.599 h before, 45.854 h
  after. QEC rows computed before this fix are to be computed again. A program parameter without a
  value (Beverland2022's 2,048-bit `N`, named in its QEC gadget bodies) is hidden at the QEC layer as at
  the prog and PPM layers (the codex branch already did this; main refused the stage).
- **Textbook Shor (2026-10-23).** Its inverse transform has m(m-1)/2 = 8.4·10⁶ controlled
  rotations at m = 4,096. At the prog layer `split qftInv 1` makes each `i` one unit, whose
  canonical events are shared across the units; a unit per pair took 37 GB. At the PPM layer a
  run without binders is extracted once per relocation key, the value of its expressions with its
  data qubits relative to the lowest, and moved (`Longest_path.translate`), so a pair costs a
  translated instance and no extraction. The QEC planner does the same with data blocks: a run
  without binders whose extractions name its own merges is keyed by its expression values with its
  data blocks relative to the lowest, and placed on other blocks by `Longest_path.relabel` (wires
  renamed by an injective map, frame records with them). Small points give the same rows with and
  without these keys (PPM n = 64, 128, 256; QEC n = 64, 128). The planner's walk no longer caches the
  fresh charge node each unit call returns (a table per call), and a node keeps at most 2^18 cached
  results; with `OCAMLRUNPARAM=o=40` and `FORMALRV_HRS_PLAN_CACHE=0` the textbook PPM row at
  n = 256 takes 0.89 GB (1.94 GB before), about 1.1 KB per rotation pair. Past the shared-call
  memo's budget the tables of the deepest calls are dropped first: restarting every table dropped
  the entry of the call just completed, so at RSA-2048 (each multiplication around 10^4 distinct
  inner calls keyed by 6·10^4 entries) none of the 4,096 multiplications was found again, and the
  PPM walk applied 14 million units in 95 minutes before it was stopped. At n = 256 with the budget
  set to 300,000 the old rule applies 3,030,018 units and the new one 140,672, with the same row.
  The QEC planner made no shared plans (`Layer_walk.run` without `share_calls`), so every call of a
  walked gadget was walked again; `walk shared-calls` (opt-in) shares them as at the other layers.
  The textbook QEC rows are the same with and without it (2.375256, 18.685045 and 148.221555 h at
  n = 64, 128, 256) with 19 to 22 times fewer unit applications (3,030,018 against 138,286 at
  n = 256); without it the RSA-2048 walk had applied 9.6·10^7 units in 3.8 hours. Footprints are measured as macOS reports them (`top`
  `mem`, `/usr/bin/time -l` "peak memory footprint"): the resident size leaves out compressed
  pages, and a 37 GB walk showed 3 to 4.5 GB.
- Fixed on 2026-10-21: the QEC planner now keys a `ppmrot` by its axis, T count and rounds (a
  `ppmrot` alone in a run, as in a readout, left its block base unbound), and the QEC extractor binds
  the program's parameters a unit gadget's body names (Jacinto2026's `jcUnlookup` reads `bits`).
