# Testing the resource VM against written-out programs

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Speed of the VM and the
compiler](VM_COMPILER_PERFORMANCE.md)

The resource VM does not run a loop trip by trip. It walks the body once and derives the figures of the loop
from a summary. A program whose loops and calls are written out as single statements needs no summaries. If
the VM gives a program two answers, one for the short form and one for the written-out form, then a summary
rule is wrong or loose. This page describes the tests built on that comparison.

## What is compared

Each random case is printed in three forms:

| Form | Content |
|---|---|
| `loop` | the program with its loops and gadgets |
| `flat_calls` | every trip written out, gadget calls kept |
| `flat_inline` | every statement written out at its own time |

A report of the `loop` form is compared with an *oracle*, the report of a form or VM that does not use the
rule in question.

| Property | Statement | If it fails |
|---|---|---|
| P1 | If the loop form validates, the oracle validates | Wrong admission: the rule is unsound |
| P2 | No figure of the loop form (runtime, qubits, services, counts, qubit-time) is below the oracle's | Under-count: the rule is unsound |
| P3 | The loop form validates whenever the oracle does, with equal figures | Counted only: a summary may refuse more or charge more |

## Oracles

- **The written-out forms** on the same VM. They share the frame check and the primitive rules with the loop
  form, so an error there stays hidden.
- **A switch.** The VM with one mechanism off, for example `FORMALRV_VM_NO_REUSE=1` (no reuse by
  translation), `FORMALRV_VM_NO_PARAM=1` (no walks with parameters) or `FORMALRV_VM_NO_WIRES_DIFFER=1`. Its
  figures are bounds of their own, so only P1 is required.
- **An independent sweep** (`ftq_vm/differential/sweep.py`). It reads the written-out statements, adds up
  qubits and services over time, and checks when records are written and decoded. It shares no code with the
  VM.
- **The Python reference VM** (`ftq_vm/sysprog.py`), run on the same cases by
  `python -m ftq_vm.differential.oracle_c [COUNT] [SEED]`. That command only reports how many cases the
  reference VM reads and executes.

## The campaign

```sh
python -m ftq_vm.differential.campaign --vm ftq_vm/ocaml/_build/default/resource_vm.exe \
    --generator records --count 300 --seed 1 --out DIR
```

| Generator | Cases |
|---|---|
| `known_bugs` | Three programs that must be refused: a non-affine address argument, two strides that meet, a fixed qubit inside a translated range |
| `smoke` | Overlapping trips with and without a loop that is cut into regions |
| `records` | Record cells written, decoded and read, sometimes too early, in a loop, across trips, in the caller or in a gadget |
| `record_siblings` | A loop or call that reads one cell per trip next to another statement that writes or decodes the cells |

Every case runs in four configurations: contract or measured services, each with and without the
classical-memory report (`--configs`). `--switch NAME=VALUE` sets a variable for all runs, and
`--oracle-switch NAME=VALUE` adds the switch oracle. The exit code is 1 if P1 or P2 fails, and the listings
of each failing case are written to `DIR`.

A generator is useful only if many of its cases are refused in the written-out form, because P1 is tested on
refusals. The campaign prints these counts. The three cases of `known_bugs` are refused in every form, with
`SSA_REALLOCATION`, `DOUBLE_ALLOCATION` and `QUBIT_BUSY`.

`scripts/checks/check_perf_equivalence.py vm-random` uses the same generators to compare two builds of the
VM.

## Differential tests in the dune suite

`dune runtest --root ftq_vm/ocaml` runs these tests from fixed seeds or on fixed listings:

| Test | Comparison |
|---|---|
| `tail_loops.ml` | Loops and calls against every trip written out, for the qubit peak with and without `--memory-tails` ([VM_PEAK_STAIRCASE.md](VM_PEAK_STAIRCASE.md)) |
| `wires_differ.ml` | Gadgets on two wires against their calls written out, with and without the rule for wires that differ ([walks with parameters](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md#walks-with-parameters)) |
| `neutral_cache.ml` | One listing under different memory bounds: the same verdict ([VM_NEUTRAL_CACHE.md](VM_NEUTRAL_CACHE.md)) |
| `progress_lines.ml` | A run with progress lines against a run without |
| `vm_equiv.ml` | Two builds of the VM on the same listings; in the suite, one build against itself |

Several files in `ftq_vm/ocaml/test/cases` hold a written-out form beside the loop, or its figures.

## Limits

- Testing finds wrong rules. It does not show that none is left.
- The generators cover pipelined loops, storage and records. `step` loops, `case`, tables and maintenance
  are covered by the dune suite only.
- The campaign is Python and will be replaced by OCaml tests ([From Python to
  OCaml](PYTHON_TO_OCAML_MIGRATION.md)). New differential tests are written in OCaml.
