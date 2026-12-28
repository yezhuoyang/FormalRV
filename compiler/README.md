# Compiler: from a paper's circuit to a timed physical schedule

[FormalRV](../README.md) · [Resource VM](../ftq_vm/README.md) · [MeasureReset example](../FormalRV/Examples/MeasureReset/README.md) · [Lean soundness of the lowering](../FormalRV/Compile/README.md) · [Design documents](../docs/README.md)

The OCaml compiler lowers a logical program through four text languages. Each stage makes more of
the hidden cost explicit: a logical measurement becomes encoded blocks, syndrome extraction,
physical gates, routes, ancilla requests, decoder jobs and timing. The last stage, `.sysprog`, is
judged by the independent [resource VM](../ftq_vm/README.md); the compiler's own totals are not
trusted.

| Stage | Executable | Extra inputs | What becomes explicit | Design |
|---|---|---|---|---|
| `.prog` → `.qppm` | `prepare_qppm` | none | Pauli-product measurements and rotations, magic states, Pauli frames | [PROG_TO_QPPM_PASSES.md](../docs/design/PROG_TO_QPPM_PASSES.md) |
| `.qppm` → `.qec` | `prepare_qec` | code, distance, optional layout | code blocks, merges and splits, extraction rounds, decodes, corrections | [QPPM_TO_QEC_PASSES.md](../docs/design/QPPM_TO_QEC_PASSES.md) |
| `.qec` → `.sysprog` | `qec_sys_staged` | machine, parameter point | physical operations with start times, system calls, gadget contracts | [QEC_TO_SYS_PASSES.md](../docs/design/QEC_TO_SYS_PASSES.md) |

Gadgets and loops are kept where the passes support them, so a paper-scale program stays a
readable listing. An unsupported case is refused; it is not dropped or silently approximated.

## Build

Requirements: OCaml 5.3 with Dune 3, Zarith and Yojson (opam), and the repository's Lean
toolchain for the verified expression normaliser `nexpr_canon`, which `qec_sys_staged` always
starts. Run the compiler from inside the repository, where it finds that normaliser.

```sh
eval $(opam env)
lake build nexpr_canon
(cd compiler && dune build)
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

From the repository root, compile it through the three stages and judge the listing:

```sh
mkdir -p compiler/_scratch/reset
compiler/_build/default/bin/prepare_qppm.exe --source FormalRV/Examples/MeasureReset/reset.prog -o compiler/_scratch/reset/reset.qppm
compiler/_build/default/bin/prepare_qec.exe compiler/_scratch/reset/reset.qppm --code surface --distance 3 -o compiler/_scratch/reset/reset.qec
compiler/_build/default/bin/qec_sys_staged.exe compiler/_scratch/reset/reset.qec --machine FormalRV/Examples/MeasureReset/reset.machine --opt derive-contracts,region-qubits --maintenance explicit --point FormalRV/Examples/MeasureReset/empty.inputs -o compiler/_scratch/reset/reset.sysprog
ftq_vm/ocaml/_build/default/resource_vm.exe compiler/_scratch/reset/reset.sysprog --json --validate-resources
```

**Installed commands.** `dune install` in `compiler/` (opam package `formalrv`) installs one program per
stage and the command `formalrv`, which runs them: `formalrv qppm`, `formalrv qec` and `formalrv sys` are
`prepare_qppm.exe`, `prepare_qec.exe` and `qec_sys_staged.exe` above, with the same arguments, and
`formalrv vm` is the resource VM once its package `formalrv-vm` (`ftq_vm/ocaml`) is installed too. The VM
stays a separate package so that it shares no code with the compiler. `formalrv sys` asks the verified
normaliser `nexpr_canon`: the one built in the repository it runs in, else the file the variable
`FORMALRV_NEXPR_CANON` names, else the one installed beside it.

What each stage adds in this example:

- `.qppm`: `measure Z q[0] -> c[1+0]` and a guarded `frame X q[0]`; the X gate becomes a Pauli
  frame update.
- `.qec`: the [[9,1,3]] surface code's checks and logicals; the logical Z measurement becomes a
  merge with a helper qubit, three rounds of the merged checks, two decodes and a split.
- `.sysprog`: 219 dynamic instructions (routes, CNOT and CZ gates, measurements, ancilla
  requests and releases, two decoder jobs, calls of the round helper `surfaceRound`) ending with
  `pauli_frame_update X data[0], X data[3], X data[6]` at 36,850 ns.

The compiler derives the contract `spec program: resource { qubits: 18 total, runtime: 36875 ns }`.
The VM recomputes the schedule on its own and answers `RESOURCE_VALIDATED`: at most 18 physical
qubits (the block's 9 data qubits and the helpers), 36,875 ns, 2 decoders reserved at once. The
example demonstrates the whole path on one encoded qubit; it is not a fault-tolerance argument.

The staged compiler's main options:

- `--opt derive-contracts`: every printed contract is derived from the schedule at the point
  given by `--point FILE` (`name=value` lines; empty here because the program has no parameters).
  The machine file must be in canonical form (`--canonical-machine` prints it). Without this option
  the contracts come from a system specification, `--system-spec FILE`.
- `--opt region-qubits` (with `derive-contracts`): qubit counts per summarised region, the
  figure the VM measures for a loop of calls.
- `--maintenance background|explicit|none`: idle blocks kept alive by the VM's maintenance service
  (the default), by explicit stabilizer rounds during each extraction, or not at all.
- `--report FILE` (with `derive-contracts`) writes the derived contracts and the inputs' md5 as
  JSON, the compile report a machine point keeps; `--dump DIR` writes each intermediate program.

The staged compiler runs its own checks on every pass (templates against the declared code,
system-call placement, allocation, capacities and spans, operation preservation, listing checks)
and refuses a compile that fails one. These are compile-time checks, not the VM's verdict.

## Optional passes

Optimizations are separate passes, off unless named. A pass is meant to change cost only; an
approximate one (`synth-rotations`, `case-rotations`) says so and keeps its error explicit.

- `prepare_qec --opt NAME` (repeatable, one name each) selects `.qppm`/`.qec` rewrites. Running
  `prepare_qec.exe` with no arguments prints the list; the registry is
  [`lib/qppm_to_qec/optional_passes.ml`](lib/qppm_to_qec/optional_passes.ml). Older
  `FORMALRV_*` environment aliases still select passes and are reported as deprecated.
- `qec_sys_staged --opt a,b` (comma-separated) selects scheduling and system-level options,
  listed in `Sysc.optimizations` ([`lib/qec_to_sys/sysc.ml`](lib/qec_to_sys/sysc.ml)) and
  described in section 4.6a of the design document. An unknown name is refused.

Examples: `fuse-hcxh` turns H·CX·H into one surgery CZ; `fuse-ccz` and `autoccz` replace seven
π/8 injections by one CCZ or AutoCCZ state; `stream-z` runs a cold operand's Z-only work on a
hot correlated copy. Fewer injections do not by themselves prove a faster program: the factory
contract, decoder response and extra storage still count, and the VM judges the result.

`prepare_qec` lowers with the verified pass chain and prints which lowering ran. A few passes
exist only in the older rule table R1 (`ccz-twist`, `autoccz`, `batch`, `parallel-toffoli`,
`uniform-fixups`, `pipeline-carry` and the `transversal-*` passes other than `transversal-cx`; `r1_only` in
[`lib/qppm_to_qec/qec_lowering.ml`](lib/qppm_to_qec/qec_lowering.ml)); selecting one makes it
lower with R1. Some passes run in the chain without a Lean pass yet (`reset-read`,
`record-fanout`), and the run says "not verified end to end". For a multi-family layout the Lean
theorem is `compile_soundMP`, and the run says that it does not check the hypotheses. See
[pass coverage](../FormalRV/Compile/Passes/README.md).

## Machine inputs and contracts

A machine file declares capacities and latencies, each with its unit: `qubits: 9739 total`,
`gate2q_ns: 50 ns`, `classical_data_bandwidth: 128 bits/us`. A missing unit, a missing field or
an unknown field (such as `cycle_ns`) is refused; the QEC cycle time follows from the operations.
Factories are contracts (`spec factory`, `spec factory_ccz`, `spec factory_autoccz`,
`spec factory_y`) with output size, workspace, latency and services; their internals are
assumptions, not derived.

- A machine may declare a paper's premise: a construction the paper relies on but does not
  demonstrate, priced at the paper's claim (`qec_sys_staged --opt premise=NAME`;
  [premise layer](../docs/design/PREMISE_LAYER.md)). A verdict that uses one is conditional on
  it; `bin/premise_attribution.exe` tabulates each premise's share of the gap.
- `bin/distance_budget.exe pick` reads a VM verdict and an error model and prints the smallest
  code distance whose logical failure fits the budget; `scale` rewrites a machine for another
  distance by the distance rule (`FormalRV/QParamSpecSys/Machine/DistanceScaling.lean`).
- `--specialize NAME=NAT` on `prepare_qec` fixes a parameter (the output covers that slice
  only); `--layout FILE` places logical ranges on several code families.

## Source layout

`lib/` is one dune library per folder, `formalrv_<folder>`. A folder uses only the folders that its `dune`
file names, so the rows below are layers: a folder uses folders above it in the table and none below.
Programs open `Formalrv_compile`, which names every module of every layer (`lib/dune` generates it).

| Folder | Holds | Uses |
|---|---|---|
| `lib/parallel` | The worker pool | |
| `lib/expr` | Index expressions: the type, comparison, and the call to the verified normaliser `nexpr_canon` | |
| `lib/syntax` | Syntax trees, readers and printers of the four languages; code, machine and specification declarations; the staged compiler's intermediate language | `expr` |
| `lib/algebra` | Decision procedures the stages share: linear forms, the prover of index equalities and inequalities, intervals, the stabilizer tableau, Pauli rows, transversal-gate certificates | `expr`, `syntax` |
| `lib/inputs` | Machine and contract inputs: factories, decoders, premises, service ports, table delivery, lifted-product codes | `expr`, `syntax`, `algebra` |
| `lib/qec_admission` | `.qec` admission: scope, capacity and surgery certificates, the layout of codes on logical wires | the four above but `parallel` |
| `lib/prog_to_qppm` | `.prog` → `.qppm` | `expr`, `syntax` |
| `lib/qppm_to_qec` | `.qppm` → `.qec`: the verified pass chain (`lower_*`), R1, the surgery generators and the source analyses they run | all above but `parallel` |
| `lib/qppm_passes` | Optional `.qppm` → `.qppm` rewrites | all above but `parallel`, `inputs` |
| `lib/qec_to_sys` | `.qec` → `.sysprog`: the staged compiler (`sysc_*`, passes P0–P7) | all above but `prog_to_qppm`, `qppm_passes` |
| `lib/legacy_r2` | The earlier lowering R2 behind `bin/qec_sys`, kept for the tests that still call it; no new work goes here | `expr`, `syntax`, `inputs`, `qec_admission`, `qppm_to_qec`, `qec_to_sys` |
| `lib/export` | Lean exports of compiled artifacts | `expr`, `syntax`, `prog_to_qppm`, `qppm_to_qec`, `qec_to_sys` |
| `lib/sys_to_stim` | Noisy Stim circuits from `.sysprog` gadgets ([STIM_LER_EXPORT.md](../docs/design/STIM_LER_EXPORT.md)) | `expr`, `syntax`, `algebra` |
| `bin/` | Executables: the three stages above, `qec_sys`, `main` (the R1 driver), `check_qec_requires`, `distance_budget`, `service_check`, `factory_rate`, `premise_attribution`, `sys_stim`, `gate_alphabet`, the code tools `lp_canonical`, `lp_surgery`, `merged_code`, `window_trace`, and the Lean exporters `export_*` |
| `test/` | The tests `dune test` runs |
| `tools/` | Hand-run fixture generators, the R1 equivalence oracle, staged-listing replay and mutants |
| `analysis/` | Paper models and exports (`system_sensitivity`, `residue_instance`, `ionq_source`, `ionq_codes`) |
| `examples/` | Small `.qppm` inputs and the [multicode walkthrough](examples/multicode/README.md) |

A program stage under `FormalRV/` may be a folder `NAME.<ext>/` of member files. The tools read
and write both forms through the shared reader ([PROGRAM_STAGE_FOLDERS.md](../docs/design/PROGRAM_STAGE_FOLDERS.md));
do not join member files yourself or edit generated members by hand. Scratch output goes under
`compiler/_scratch/` (ignored by git) and is deleted when the work is done.

## What a compile establishes

A compile produces an artifact; it proves nothing by itself.

- Resources: only the VM's verdict on the listing admits a schedule.
- Meaning: the [Lean compiler proofs](../FormalRV/Compile/README.md) distinguish a proved
  transformation rule, validation of one emitted file, and a complete theorem from source to
  target. An OCaml run, a round trip or a matching snapshot establishes neither of the last two.
  The staged compiler's Lean rulebook is [`FormalRV/Compile/SysPasses`](../FormalRV/Compile/SysPasses);
  many optional passes have no Lean statement, and the design documents say which.
- Paper results: see the [paper audits](../FormalRV/Audit/README.md).

## Tests

From `compiler/`:

```sh
dune test                                    # the suite CI runs
dune build @test/runtest-surgery_semantics   # one test by name
dune build @test/slow                        # the fused CX/CZ channel test, about 4.5 min
```

The circuit tests compare small generated channels with independent ideal calculations and
check deliberate corruptions. They complement the proofs; they do not prove fault tolerance at
arbitrary size.
