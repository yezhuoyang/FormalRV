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

   Three walk options exist (2026-10-21, Beverland2022 and Pinnacle). A spec without them walks as
   before. The first two only add dependencies, so the result is still a checked upper bound:
   - `marks`: a unit's record marks join its wires as the reference of the lagging-wire rule.
     Use it for a frame-limited stage, whose Pauli-frame records run ahead of its wires (a
     Toffoli helper that corrects after its last measurement); without it no unit recurs.
   - `wide-parities`: a parity over more than 65,536 program records (source cells at the QEC
     layer) reads every program record at once: the latest write of any of them, and every
     later program-record write waits for it. A unit that writes a program record after such a
     read is refused.
   - `free-table-indices` (read by the count walks: a PPM stage's census, checked against the
     walk's scheduled states, and `--expected-attempts`'): an index into an unavailable
     table keys nothing, since the table's value is unavailable at every index; a loop whose body
     reaches the index only through such a table is counted once and multiplied (Pinnacle's prime
     loop through `Pmod[prime]`: 21 seconds instead of more than 50 minutes).

   Choose as timed macros the paper's arithmetic primitives: adders, lookups, power products. Every
   Toffoli of the source must lie in a timed macro; the prog run refuses uncovered Toffolis, and the QEC
   run compares its CCZ requests with the source census. Gadgets that call timed macros are walked
   through their loops and calls. A unit too large for one event list is cut further, automatically:
   a run of statements walks one more loop level, and a QEC gadget with calls inside that is large and
   extracted for many arguments is walked through its calls. Each such cut restarts the plan; where a
   gadget is known to be too large (an inverse QFT over the whole exponent register), `decompose`
   names it and `split` the loop depth of its runs, and the plan starts with them cut. Finer units
   are meant to keep every dependency, so that the longest path does not change; two cases where they
   do not are in "Known limits" (2026-11-17). Decomposing a timed macro at the PPM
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
| CainXu2026 prog / PPM / QEC | 1.9 h / about 1.5 h / 1.5 h | 7.4 / 11.8 / 13.9 GB |
| Zhou2025 prog / PPM / QEC | 9 min / 58 min / 1.4 h | 3.0 / 12.0 / 6.0 GB |
| Jacinto2026 prog / PPM / QEC | 1.0 h / 11.3 h / 11.9 h (checked beside) | 3.4 / 10.5 / 5.9 GB |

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

- a record of the program;
- the Pauli frame of a program wire, moved with the wire;
- a record of a walked gadget's call frame, fresh at each call;
- a run of consecutive outcomes of that frame, taken as one (PPM);
- bits of a QEC outcome band, whose every write is a fresh value.

Naming records alike only adds dependencies.

Records that order nothing are dropped before the walk:

- a record no unit writes;
- a band write no band read overlaps;
- a band read no band write overlaps.

Two cases are refused, because nothing would order them. If a new paper's stage meets one, the error
names the unit:

- a QEC decode of bits an earlier unit wrote;
- a logical ancilla allocated in one unit and used in another.

## Known limits (2026-10-21, Zhou2025 and Jacinto2026)

- **Open, 2026-11-17: a finer cut can lose dependencies, so a row can be below the stage's longest
  path.** Found on the Alice & Bob stages: `AliceBob.qec` walks to 49,734,322,623,000 ns with its
  `timed` macros as units and to 50,207,550,852,000 ns (+0.95%) with whole gadgets as units;
  `AliceBobLdpc.qppm` to 101,163,793,708,000 ns and 102,987,635,222,000 ns (+1.80%). Two causes, each
  reproduced on a stage of a few statements:
  - *A source cell loses its identity across units.* The QEC planner's unit key leaves the indices of
    source cells out (`stmt_data_exprs` in `qec_plan.ml`), and their variables are bound to the
    relocation base in every unit. A cell stored in a gadget through its formal and read by its
    caller's run is then two records, and the read does not wait for the store (101 ticks walked, 201
    in one run).
  - *A unit called under a guard does not wait for the guard's record.* A guard around a call is an
    envelope with no read (`Guard (_, b) -> Envelope (Zero, ..)`); the units inside start without the
    record the guard reads (`when source c[5]: g(..)`: 101 ticks walked, 202 with the statements
    under the guard in one run).

  `qppm_plan.ml` and `prog_plan.ml` have the same two patterns. With source cells keyed (an
  experiment, not installed), every cut of `AliceBobLdpc.qec` at two primes that keeps its guarded
  calls inside units gives one value. Rows of the other audits computed with units below a guarded
  call or on both sides of a stored source cell are to be computed again once the planner keys the
  cells and gives the envelope its read; how many units the keys then leave shared is not measured.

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
