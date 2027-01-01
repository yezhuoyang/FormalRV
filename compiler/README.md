# Compiler: from a paper's circuit to a timed physical schedule

[FormalRV](../README.md) · [Resource VM](../ftq_vm/README.md) · [MeasureReset example](../FormalRV/Examples/MeasureReset/README.md) · [Lean soundness of the lowering](../FormalRV/Compile/README.md) · [Design documents](../docs/README.md)

The OCaml compiler lowers a logical program through four text languages. A logical measurement becomes
encoded blocks, syndrome extraction, physical gates, routes, ancilla requests, decoder jobs and start times.
The [resource VM](../ftq_vm/README.md), which shares no code with the compiler, judges the last stage.

| Stage | Executable | Extra inputs | What becomes explicit | Design |
|---|---|---|---|---|
| `.prog` → `.qppm` | `prepare_qppm` | none | Pauli-product measurements and rotations, magic states, Pauli frames | [PROG_TO_QPPM_PASSES.md](../docs/design/PROG_TO_QPPM_PASSES.md) |
| `.qppm` → `.qec` | `prepare_qec` | code, distance, optional layout | code blocks, merges and splits, extraction rounds, decodes, corrections | [QPPM_TO_QEC_PASSES.md](../docs/design/QPPM_TO_QEC_PASSES.md) |
| `.qec` → `.sysprog` | `qec_sys_staged` | machine, parameter point | physical operations with start times, system calls, gadget contracts | [QEC_TO_SYS_PASSES.md](../docs/design/QEC_TO_SYS_PASSES.md) |

Gadgets and loops are kept where the passes support them, so a program of paper scale stays a readable
listing. The compiler refuses a case that it does not support.

## Build

Requirements: OCaml 5.3 with Dune 3, Zarith and Yojson (opam), and the repository's Lean toolchain. The last
stage always starts `nexpr_canon`, the normalizer of index expressions that is verified in Lean. The compiler
finds it when it runs from inside the repository.

```sh
eval $(opam env)
lake build nexpr_canon
(cd compiler && dune build)
dune build --root ftq_vm/ocaml
```

## Compile a small example

[`FormalRV/Examples/MeasureReset`](../FormalRV/Examples/MeasureReset/README.md) holds a one-qubit
reset: measure, then flip the qubit if the outcome is 1.

```
code surface d=3

program reset[q: 1, c: 1]:
  measure 0 ↦ c[0]
  when c[0]:
    X(0)
```

From the repository root, compile it through the three stages and check the listing:

```sh
mkdir -p compiler/_scratch/reset
compiler/_build/default/bin/prepare_qppm.exe --source FormalRV/Examples/MeasureReset/reset.prog -o compiler/_scratch/reset/reset.qppm
compiler/_build/default/bin/prepare_qec.exe compiler/_scratch/reset/reset.qppm --code surface --distance 3 -o compiler/_scratch/reset/reset.qec
compiler/_build/default/bin/qec_sys_staged.exe compiler/_scratch/reset/reset.qec --machine FormalRV/Examples/MeasureReset/reset.machine --opt derive-contracts,region-qubits --maintenance explicit --point FormalRV/Examples/MeasureReset/empty.inputs -o compiler/_scratch/reset/reset.sysprog
ftq_vm/ocaml/_build/default/resource_vm.exe compiler/_scratch/reset/reset.sysprog --json --validate-resources
```

The logical measurement becomes a merge with a helper qubit, three rounds of the merged checks, two decodes and
a split. The X gate becomes a Pauli frame update, the last of the 219 instructions of the listing, at
36,850 ns. The compiler derives the contract
`spec program: resource { qubits: 18 total, runtime: 36875 ns }`. The VM recomputes the schedule and answers
`RESOURCE_VALIDATED`: at most 18 physical qubits (the 9 data qubits of the block and the helpers), 36,875 ns,
and 2 decoders reserved at once. The [MeasureReset guide](../FormalRV/Examples/MeasureReset/README.md) shows
what each stage prints.

`--dump DIR` at the end of the `prepare_qppm --source` command writes the program after each of the passes P3 to P6
into `DIR`; `qec_sys_staged` takes the same option for its passes.

## The `formalrv` command

`dune install` in `compiler/` (opam package `formalrv`) installs one program per stage and the command
`formalrv`, which runs them with the arguments shown above.

| Command | Runs |
|---|---|
| `formalrv qppm` | `prepare_qppm` |
| `formalrv qec` | `prepare_qec` |
| `formalrv sys` | `qec_sys_staged`. It takes `nexpr_canon` from the repository it runs in, else from the file that the variable `FORMALRV_NEXPR_CANON` names, else from its own folder. |
| `formalrv noise` | `sys_stim`: where a `.qppm` can fail and what each fault does ([LOGICAL_NOISE_LOCATIONS.md](../docs/design/LOGICAL_NOISE_LOCATIONS.md)), and noisy Stim circuits of a `.sysprog` ([STIM_LER_EXPORT.md](../docs/design/STIM_LER_EXPORT.md)) |
| `formalrv vm` | The resource VM, from the separate opam package `formalrv-vm` (`ftq_vm/ocaml`) |

## Options of the last stage

| Option of `qec_sys_staged` | Effect |
|---|---|
| `--opt derive-contracts` | Derives every printed contract from the schedule at the point that `--point FILE` gives (`name=value` lines, none for a program without parameters). The machine file must be in canonical form, which `--canonical-machine` prints. Without this option the contracts come from `--system-spec FILE`. |
| `--opt region-qubits` | With `derive-contracts`: counts qubits per summarized region, as the VM does for a loop of calls. |
| `--maintenance background\|explicit\|none` | Keeps idle blocks alive by the VM's maintenance service (the default), by explicit stabilizer rounds during each extraction, or not at all. |
| `--report FILE` | With `derive-contracts`: writes the derived contracts and the md5 of the inputs as JSON. |
| `--dump DIR` | Writes each intermediate program. |

The staged compiler checks every pass (templates against the declared code, placement of system calls,
allocation, capacities and spans, preservation of operations, the listing) and refuses a compile that fails.

## Optional passes

Optimizations are separate passes, off unless named. A pass changes cost only, except an approximate one
(`synth-rotations`, `case-rotations`), which keeps its error explicit.

- `prepare_qec --opt NAME` (repeatable, one name each) selects `.qppm` and `.qec` rewrites. `prepare_qec.exe`
  without arguments prints the list, which
  [`lib/qppm_to_qec/optional_passes.ml`](lib/qppm_to_qec/optional_passes.ml) defines. The `FORMALRV_*`
  environment variables that also select passes are deprecated, and the compiler reports each one it finds.
- `qec_sys_staged --opt a,b` (comma-separated) selects scheduling and system options. They are listed in
  `Compile_options.optimizations` ([`lib/qec_to_sys/driver/compile_options.ml`](lib/qec_to_sys/driver/compile_options.ml)) and described in section 4.6a of
  [the design document](../docs/design/QEC_TO_SYS_PASSES.md). An unknown name is refused.

For example, `fuse-hcxh` turns H·CX·H into one surgery CZ, `fuse-ccz` replaces seven π/8 injections by one CCZ
state (with `autoccz`, by one AutoCCZ state), and `stream-z` runs the Z-only work of a cold operand on a hot
correlated copy. Fewer injections do not always give a faster program, because the factory contract, the
decoder response and the extra storage still count.

`prepare_qec` prints which lowering ran:

| Lowering | When | Lean status |
|---|---|---|
| The pass chain | By default | Verified, except for the cases below |
| The pass chain with `reset-read`, `record-fanout`, `when !` or `prepare \|AutoCCZ>` | The pass is selected or the source uses the construct | No Lean pass covers them. The run prints "not verified end to end". |
| The pass chain with a layout of several code families | `--layout FILE` | The theorem is `compile_sound_frontPasses`. The run prints that it does not check the hypotheses. |
| The older rule table R1 | With `ccz-twist`, `autoccz`, `batch`, `parallel-toffoli`, `uniform-fixups`, `pipeline-carry` or a `transversal-*` pass other than `transversal-cx` (`r1_only` in [`qec_lowering.ml`](lib/qppm_to_qec/qec_lowering.ml)), or with `--r1` | Not verified |

See [pass coverage](../FormalRV/Compile/Passes/README.md).

## Machine inputs and contracts

A machine file declares capacities and latencies, each with its unit: `qubits: 9739 total`,
`gate2q_ns: 50 ns`, `classical_data_bandwidth: 128 bits/us`. A missing unit, a missing required field and an
unknown field are refused. There is no field for the QEC cycle time, which follows from the operations.
Factories are contracts (`spec factory`, `spec factory_ccz`, `spec factory_autoccz`, `spec factory_y`) with
output size, workspace, latency and services. Their internals are assumptions.

- A machine may declare a premise: a construction that a paper relies on but does not demonstrate, priced at
  the paper's claim (`qec_sys_staged --opt premise=NAME`, [premise layer](../docs/design/PREMISE_LAYER.md)).
  A verdict that uses one is conditional on it. `bin/premise_attribution.exe` tabulates what each
  premise changes in the audited runtime and qubits.
- `bin/distance_budget.exe pick` reads a VM verdict and an error model and prints the smallest code distance
  whose logical failure fits the budget. `scale` rewrites a machine for another distance by the distance rule
  ([`DistanceScaling.lean`](../FormalRV/QParamSpecSys/Machine/DistanceScaling.lean)).
- `prepare_qec --specialize NAME=NAT` fixes a parameter, and the output covers that value only.
  `prepare_qec --layout FILE` places logical ranges on several code families.

## Source layout

`lib/` is one dune library per folder, `formalrv_<folder>`. A folder uses only folders above it in the table.
Programs open `Formalrv_compile`, which names every module of every layer (`lib/dune` generates it).

| Folder | Holds | Uses |
|---|---|---|
| `lib/parallel` | The worker pool | |
| `lib/expr` | Index expressions: the type, comparison, and the call to the verified normalizer `nexpr_canon` | |
| `lib/syntax` | Syntax trees, readers and printers of the four languages; code, machine and specification declarations; the staged compiler's intermediate language | `expr` |
| `lib/algebra` | Decision procedures the stages share: linear forms, the prover of index equalities and inequalities, intervals, the stabilizer tableau, Pauli rows, transversal-gate certificates | `expr`, `syntax` |
| `lib/inputs` | Machine and contract inputs: factories, decoders, premises, table delivery, lifted-product codes | `expr`, `syntax`, `algebra` |
| `lib/qec_admission` | `.qec` admission: scope, capacity and surgery certificates, the layout of codes on logical wires | the four above but `parallel` |
| `lib/prog_to_qppm` | `.prog` → `.qppm` | `expr`, `syntax` |
| `lib/qppm_to_qec` | `.qppm` → `.qec`: the verified pass chain (`lower_*`), R1, the surgery generators and the source analyses they run | all above but `parallel` |
| `lib/qppm_passes` | Optional `.qppm` → `.qppm` rewrites | all above but `parallel`, `inputs` |
| `lib/qec_to_sys` | `.qec` → `.sysprog`: the staged compiler (`sysc_*`, passes P0–P7) | all above but `prog_to_qppm`, `qppm_passes` |
| `lib/export` | Lean exports of compiled artifacts | `expr`, `syntax`, `prog_to_qppm`, `qppm_to_qec`, `qec_to_sys` |
| `lib/sys_to_stim` | Noisy Stim circuits from `.sysprog` gadgets ([STIM_LER_EXPORT.md](../docs/design/STIM_LER_EXPORT.md)) | `expr`, `syntax`, `algebra` |

| Folder | Holds |
|---|---|
| `bin/` | The three stages, `formalrv`, `prog_passes`, `check_qec_requires`, `qec_data_probe`, `distance_budget`, `service_check`, `factory_rate`, `premise_attribution`, `sys_stim`, `gate_alphabet`, the code tools `lp_canonical`, `lp_surgery`, `merged_code`, `window_trace`, and the Lean exporters `export_*` |
| `test/` | The tests that `dune test` runs |
| `tools/` | Fixture generators run by hand, the R1 equivalence oracle, replay and mutants of staged listings |
| `analysis/` | Paper models and exports (`system_sensitivity`, `residue_instance`, `ionq_source`, `ionq_codes`) |
| `examples/` | Small `.qppm` inputs ([guide](examples/README.md)) and the [multicode walkthrough](examples/multicode/README.md) |

A program stage under `FormalRV/` may be a folder `NAME.<ext>/` of member files. The tools read and write
both forms ([PROGRAM_STAGE_FOLDERS.md](../docs/design/PROGRAM_STAGE_FOLDERS.md)). Do not join member files or
edit generated ones by hand. Write scratch output under `compiler/_scratch/` (ignored by git) and delete it
when the work is done.

## What a compile establishes

Only the VM's verdict on the listing admits a schedule. For the meaning, the
[Lean compiler proofs](../FormalRV/Compile/README.md) distinguish a proved transformation rule, the validation
of one emitted file, and a theorem from source to target. An OCaml run, a round trip or a matching snapshot
gives neither of the last two. The Lean rules of the staged compiler are in
[`FormalRV/Compile/SysPasses`](../FormalRV/Compile/SysPasses). Many optional passes have no Lean statement, and
the design documents say which. The results for papers are in the [paper audits](../FormalRV/Audit/README.md).

## Tests

`test/X` tests `lib/X`, and the tests of one module are called `<module>_tests.ml`. Three folders serve all of them: `support` (what tests share), `meaning` (what a program does
to a quantum state, before and after compilation, and whether its `resource` rows hold) and `fuzz` (random programs). From `compiler/`:

```sh
dune test                                                 # the suite that CI runs
dune build @test/qppm_to_qec/runtest                      # one folder
dune build @test/qppm_to_qec/runtest-surgery_semantics    # one test by name (dune 3.20)
dune exec test/fuzz/fuzz.exe -- --count 2000              # random programs
```

[CheckRandomPrograms](../scripts/lean_checks/CheckRandomPrograms.lean) compiles random programs with the rules in Lean
and compares the result with the output of this compiler.

The circuit tests compare small generated channels with independent ideal calculations and check deliberate
corruptions. They do not prove fault tolerance at arbitrary size.
