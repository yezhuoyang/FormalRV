# Runtime of a program at every stage

[Documentation guide](../README.md) ·
[Resource counters and layer runtimes](../../FormalRV/Resource/README.md) ·
[Resource VM](../../ftq_vm/README.md) · [Paper audits](../../FormalRV/Audit/README.md)

A paper gives one run time. FormalRV gives one at every stage of the compilation, so that a difference can be
traced to the stage where it arises. This page defines the runtime of the `.prog`, `.qppm` and `.qec` stages,
says how it is computed and checked, and what a new paper needs. `FormalRV/Audit/<Paper>/Resource/Runtime/`
holds the result for each audited paper.

## The five rows

| Row | Runtime |
|---|---|
| Paper | the paper's own calculation |
| `.prog`, `.qppm`, `.qec` | the longest path of the whole stage's dependency graph, under the durations that this layer assumes |
| `.sysprog` | the runtime in the program contract of the listing, accepted by the VM with `--require-specs` |

Two operations depend on each other when they use the same qubit or block, or when one reads a measurement
record that the other writes. The longest path is the time of the schedule that starts every operation as
early as these dependencies allow. Work under a condition is reserved for every outcome.

The first three stages have no limit on what runs in parallel: no number of factories, decoders or routes.
Such limits belong to the machine, and the VM checks them on the last stage.

In Lean the definition is `FormalRV.Resource.Runtime.longestPath`
([`LongestPath.lean`](../../FormalRV/Resource/Runtime/LongestPath.lean)). `longestPath_attained` says that the
earliest-start schedule reaches it, and `longestPath_le_makespan` that no schedule that keeps the dependencies
is shorter.

## The files of a stage

Each stage has two files in `Resource/Runtime/`. The first states the durations, with a source for each. This
is `GE2021.prog.services` of the GidneyEkera2021 audit, with its long lines cut:

```text
services GE2021.prog
tick 500 ns
service reaction_limited_carry_toffoli 10000 ns
service double_access_lookup_toffoli 13500 ns
assumption carry_toffoli source Library/1905.09749/source/main.tex:872-873 text Every Toffoli of an adder …
assumption unavailable_tables source OURS text Lookup tables and the modulus are not instantiated: …
```

Every duration is an exact number of ticks. An assumption that the paper does not state has the source `OURS`.
The names of the services are free at the `.prog` layer, one per kind of Toffoli. At the other layers they are
fixed:

| Layer | Services |
|---|---|
| `qppm` | `joint_pauli_product_measurement`, `single_qubit_measurement`, `measured_outcome_reaction`, `ccz_state_preparation`, `t_state_preparation`, `y_state_preparation`, `rotation_t_step` |
| `qec` | `syndrome_round`, `readout_round`, `decode_reaction`, `magic_state_production` |

The second file names the stage and the bound. `GE2021.prog.runtime`:

```text
runtime GE2021.prog
layer prog
program FormalRV/Audit/GidneyEkera2021/GE2021.prog
inputs FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs
services GE2021.prog.services
paper ge2021
source FormalRV/Audit/GidneyEkera2021/GE2021.prog
timed gRunwayAdd reaction_limited_carry_toffoli
timed relocAdder reaction_limited_carry_toffoli
timed unaryQROMSegCoh double_access_lookup_toffoli
timed ge2021Unlookup double_access_lookup_toffoli
bound 17936222975500 ns
```

| Line | Meaning |
|---|---|
| `source` | the source program whose Toffolis the layer must cover |
| `timed MACRO [SERVICE]` | a source macro taken as one unit at every layer; at the `.prog` layer its Toffolis take `SERVICE` |
| `reserve TABLE` | an input table without values: both alternatives of every entry are reserved |
| `specialize FILE` | values that fix inputs |
| `decompose GADGET`, `split GADGET DEPTH` | cut this gadget into smaller units from the start |
| `walk OPTION` | an option of the walk ([below](#walk-options)) |
| `bound N ns` | the written bound; the runtime must not exceed it |

Good timed macros are the arithmetic of the paper: adders, lookups, power products. Every Toffoli of the
source must lie in a timed macro. The run at the `.prog` layer refuses a Toffoli without a service. At the
`.qppm` and `.qec` layers the magic-state requests of the schedule are compared with a separate count of the
stage or of the source.

A `<stem>.success` file states the success model of the paper, with sources, for the
[number of runs](#number-of-runs). `HierarchicalRuntime.lean` reads the services and the bounds with
`runtime_services` and `runtime_bound`, and proves the ratios between the rows. `README.md` explains the rows.

## How it is computed

The checker (`compiler/analysis/system_sensitivity/hierarchical_runtime/`) does not write out the program. It
cuts the stage into units, each a gadget or a run of statements, computes a certificate of start times for
each unit once, and walks through the program unit by unit. A unit that returns with the same relative state
is not computed again.

Between units the checker keeps, for every qubit and every record, the time of its last write and its last
access. This is what lets units overlap: a unit waits only for what it uses. The rules of composition are
proved in [`Compose.lean`](../../FormalRV/Resource/Runtime/Compose.lean):

| Rule | Theorem |
|---|---|
| Two parts fit together if the second respects the last writes and accesses of the first | `depsOK_append_frontier` |
| A certificate can be moved in time | `depsOK_shift` |
| Records and qubits can be renamed, and records merged | `valid_of_rename` |
| A repeated cycle of units can be skipped | `iter_skip` |

A cut into units must not lose a dependency. Three rules see to this:

- **A source record keeps its identity.** A record of the program is named by its index in the program's
  register, in whichever unit it occurs. In a loop whose records move with the trip by a fixed step, they are
  named relative to the trip, after a check over the whole plan that no two names stand for the same record
  (`Layer_runtime.verify_cells`).
- **Everything cut out from under a guard waits for the guard's records.** The guard becomes a unit of its
  own. A unit under the guard that writes a record the guard reads is refused (`Longest_path.guard_writes`).
- **A gadget that calls itself.** Each call has its own frame of records. A record used on both sides of the
  inner call, at least once as a write, is refused (`Frame_checks.check_frames`). The gadget must then stay
  one unit.

Other refusals are a decode of outcomes that an earlier unit wrote, and a logical ancilla that is allocated in
one unit and used in another. The error names the unit.

### Walk options

A `.runtime` file without a `walk` line uses none of these. Apart from `free-table-indices`, which concerns
counting only, each option can only delay operations, so the result stays an upper bound of the longest path.

| Option | Use |
|---|---|
| `marks` | the times of the records also decide when a unit counts as returned to the same state. It is needed when the records run ahead of the qubits; otherwise no unit is ever found again |
| `wide-parities` | a parity over more than 65,536 source records reads all source records at once |
| `wide-inputs` | `.qec`: a merge that selects its members by input records reads all source records at once |
| `one-record GADGET` | `.qppm`: all source records inside the calls of a gadget count as one. It is refused unless these records are used nowhere else |
| `loop-runs` | `.qec`: a loop without calls joins the statements around it in one unit |
| `shared-calls` | `.qec`: a call that repeats with the same arguments is one shared plan, as at the other layers |
| `free-table-indices` | the counting runs ignore an index into a table without values |

## Commands

Build with the opam switch of the [compiler guide](../../compiler/README.md):

```sh
cd compiler && dune build analysis/system_sensitivity/export_hierarchy.exe
```

From the repository root, `EXE` being that program and `CERT` a file outside the repository:

```sh
EXE --hrs both STAGE.runtime . REPORT.json CERT   # certificate, then an independent check of it
EXE --hrs pin  STAGE.runtime . REPORT.json CERT   # writes the checked runtime as the bound
EXE --hrs busy CERT.plan                          # how long each qubit is busy
EXE --hrs count CERT.plan                         # number of units and the largest repeated bodies
```

`generate` and `check` run the two halves of `both` apart, and `check` reuses the plan stored beside the
certificate. `settle` compares a bound that was written by hand. The reports are in
`Resource/Reports/HierarchicalRuntime/`. A report records the source revision, uncommitted files and the MD5
of the program that wrote it.

| Environment variable | Effect |
|---|---|
| `FORMALRV_HRS_CHECK_BESIDE=1` | the check runs beside the generation on a second core |
| `FORMALRV_HRS_PLAN_CACHE=0` | does not store the plan, which can take gigabytes |
| `FORMALRV_HRS_PLAN_ONLY=1` | stops after planning and prints the size of the plan |
| `FORMALRV_HRS_TRACE=1` | prints a line per unit |
| `FORMALRV_HRS_SHARED_MEMO_INTS`, `FORMALRV_HRS_CONTENTS_INTS` | sizes of two caches; they change the time and the memory, not the result |

A stage of the audited papers takes between seconds and half a day and up to about 12 GB. Run the large ones
one at a time.

## Number of runs

The success probability is proved for the `.qppm`, which prints a bound `1/(exp(−Λ)·b)` on the expected number
of runs: `b` is the success of the circuit without faults, `Λ` the sum over its
[noise locations](LOGICAL_NOISE_LOCATIONS.md) at the paper's error rates. The stages below are taken to
achieve these rates. They supply the time of a run, and with it the number of idle locations.

```sh
EXE --expected-attempts . OUT.json FormalRV/Audit/<Paper>/Resource/Runtime/<stem>
```

For each row this charges the printed counts of measurements and magic states, and every logical qubit of the
program for the runtime of the row, in rounds of the paper's code cycle. The `.qppm` row also charges each
temporary qubit for its lifetime in the certificate. The expected time of a row is its runtime times its
number of runs.

A stage without an accepted report is `NOT_ESTABLISHED`. A paper whose algorithm has no success theorem here
uses the success that the paper states, and its rows are `CONDITIONAL`.

## A new paper

1. Find the stages. A stage that does not exist is a row with a stated reason. It is not replaced by a stage
   of another code.
2. `.prog`: write the services, choose the timed macros and run `both`. It names the Toffolis that no macro
   covers. Compare with the paper and explain the difference before going on.
3. `.qppm`, then `.qec`: take the durations from the paper's machine, or mark them `OURS`. Run `both`, then
   `pin`.
4. Write `HierarchicalRuntime.lean` (copy one of an audited paper), import it in
   `FormalRV/Targets/<Paper>.lean`, and check it with `lake env lean`.
5. Give the paper's error rates to `Shot_count.of_paper` and compute the number of runs.
6. Explain each row in the README.

The differences between the rows have recurring causes:

- A paper counts its expensive operation and multiplies by its duration. The rest is taken to be free and to
  run beside it. The `.prog` row, with the same durations, usually agrees or is lower.
- The `.qppm` row adds what the count leaves out. Writes controlled by a table and fan-outs are joint
  measurements that share a control qubit, so they follow one another.
- The `.qec` row is lower where one merge serves many targets, and much higher where many logical qubits share
  a block, because a block takes part in one operation at a time.
- The `.sysprog` row adds waiting for routes, factories and decoders.

If the busiest qubit of `--hrs busy` is busy for nearly the whole runtime, the stage is serial.

## Known limits

- **The extraction is OCaml, not Lean.** The composition rules are proved. That the units contain exactly the
  operations and dependencies of the stage is checked by the program and its tests
  (`dune test analysis/system_sensitivity/hierarchical_runtime`), which compare walks with stages written out
  in full.
- **The row is an upper bound of the longest path, and it depends on the cut.** Every cut into units keeps all
  dependencies, but four rules add some, by an amount that depends on the units:
  - a magic-state request waits for all blocks that earlier events of its unit reached through records;
  - an argument without a value in one call of a gadget has none in every call;
  - a qubit that enters a unit much earlier than the others is moved up, so that units repeat;
  - a gadget that calls itself and is cut waits for the inner call's use of a record of the same name.

On the stages where several cuts were compared, they differ by at most a few parts in a thousand. With `one-record` the units
are cut differently as well: on three cut-down versions of the Jacinto2026 `.qppm` stage the result is between
0.03% below and 0.01% above the walk without the option, and both are upper bounds.
- **The options add dependencies.** With `wide-parities`, `wide-inputs` or `one-record` the certificate is
  checked over the dependencies of the stage and the added ones. The row is an upper bound of the stage's
  longest path, not always at or above the row without the option.
- **Pauli-frame updates are ordered.** Two updates of one qubit's frame commute, but the second waits for the
  first here.
- **Gadgets that call themselves** are refused when a record is used on both sides of the inner call, even
  when a finer analysis would show that nothing is lost.
