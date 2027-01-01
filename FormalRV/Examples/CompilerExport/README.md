# CompilerExport: output of the OCaml compiler, checked in Lean

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The compiler from `.qppm` to `.qec` is an OCaml program. The files here bring its output into Lean: a source
program, the program that the compiler made from it, and Lean modules that check how the two are related. Two
kinds of files stand side by side:

- **Fixtures** are data, written by programs of the compiler tests. A fixture proves nothing. Their names end in
  `Fixture.lean`, `Fixtures.lean`, `Source.lean`, `Snapshot.lean` or `Before.lean`, and in `.qec`.
- **Checks** are written by hand and import the fixtures.

## One example from file to theorem

The source `compiler/test/fixtures/translation/ParameterGap.qppm` prepares one of two states, depending on a
parameter:

```
params n
code surface d=1
program[q: 0, c: 1]:
  if n = 0:
    prepare |T> -> ancilla[0]
  else:
    prepare |Y+> -> ancilla[0]
  prepare |T> -> ancilla[1]
  measure Z ancilla[1] -> c[0]
```

The compiled program, [`ParameterGapFixture.qec`](ParameterGapFixture.qec), keeps both branches as loops that
run zero times or once:

```
for 0 <= rv_g0 < 1 - (1 - (1 - n)):
  alloc LogicalAncilla[0,1)
  1 magic |T> -> LogicalAncilla[0,1)
for 0 <= rv_e0 < 1 - (1 - n):
  alloc LogicalAncilla[1,2)
  prepare |Y+> -> LogicalAncilla[1,2)
```

Subtraction stops at zero. For `n = 0` the first loop runs once and the second does not; for `n > 0` it is the
other way round. Each branch has its own block, so block 0 or block 1 stays unused.

[`ArtifactGapQuantum.lean`](ArtifactGapQuantum.lean) reads the text of both files with Lean parsers
(`source_read`, `target_read`) and proves `actual_files_correct`: for every `n`, every initial record, every
outcome and every input state, the compiled program and the source end in the same encoded state with the same
records. Two altered `.qec` files are refused, one that delivers the state to the wrong block
(`wrong_delivery_refused`) and one that uses a band twice (`reused_band_refused`).

```sh
lake build FormalRV.Examples.CompilerExport.ArtifactGapQuantum
```

## The modules by subject

| Files | Subject |
|---|---|
| [`AllFixtures.lean`](AllFixtures.lean), [`manifest.tsv`](manifest.tsv) | 28 compiled programs and 34 altered copies of them, with 134 `#verify_clean` checks |
| `Artifact*` | Programs that Lean reads from the text of the `.qppm` and `.qec` files, so that the exporter need not be trusted |
| `GeneralCode*` | A program on the `[[5,1,3]]` code, which has checks of mixed X and Z type: its encoder, its logical operators and its codespace |
| `Parametric*`, `CorpusParametric*`, `LoopGap*`, `GuardedLoop*` | Loops, calls and rotations for every trip count, not for one value |
| `Preparation*`, `Injection*`, `Quarter*`, `Rotation*`, `Full*Certificate` | Delivery of `\|T⟩`, `\|Y+⟩` and CCZ states, T injection and Pauli rotations |
| `Choice*`, `NestedChoice`, `Guard*`, `Embedded*` | Branches on a parameter, branches on a record, and embedded blocks |
| `*Records*`, `*Selectors`, `Record*` | Which measurement a later read refers to, when a loop or a branch writes the same record again |
| `Call*`, `Generated*`, `Recursive*` | Calls, returned blocks and records, recursion |
| `Scoped*`, `Constructed*`, `Local*`, `Hierarchical*` | A compiler written in Lean, applied to the same sources; its result is compared with the OCaml output |
| `NativePlan*` | The allocation plan that the OCaml compiler reports, and altered plans that must be refused |
| `Passes*` | `.qec` output certified through the verified compiler passes of [Compile/Passes](../../Compile/Passes) |

The docstring of each module says what it proves and for which parameter values. A check at `n = 2` says nothing
about other values. A `Before` or `Snapshot` file is the wrong output of an earlier compiler; the module that
uses it shows that the check refuses it. Do not regenerate these files.

## `AllFixtures.lean`

Each namespace holds a source, the compiled program and its printed text. The altered copies change the compiled
program: they drop a preparation, redirect a frame update or a selector, use bands twice, or remove a loop or a
call.

| Check | Scope |
|---|---|
| Local measurement | Preparation, allocation, extraction, decode bands and split of one measurement agree with the source and with the declared code |
| Outcome selector | A correction uses the last decoded pair, not an earlier one |
| Fresh bands | A second measurement does not reuse the bands of the first |
| Whole program | Every reachable statement, record and port. Loops and calls are checked at given parameter values, for example `n = 2` or `3` |
| Quantum state and records | `checked_adaptive_correct` and `checked_adaptive_record` for `JointZZ`, `OrdinaryMeas` and `ParsedMeasurement`; every outcome sequence for `TwoAdaptiveUnits` |

`InternallyConsistentWrongTarget` measures another observable but is consistent in itself, so only the
comparison with the source refuses it. The T injections and the symbolic rotation of this file are exported and
checked locally; their complete certificates are in `FullInjectionCertificate.lean` and in the `Rotation*`
modules.

## Check and export

From the repository root:

```sh
lake build FormalRV.Examples.CompilerExport.AllFixtures
lake build FormalRV.Targets.Examples
cd compiler
dune runtest
mkdir -p _scratch/export
dune exec test/export/lean_export_tests.exe -- --aggregate-only _scratch/export
```

`FormalRV.Targets.Examples` builds most modules of this folder and takes long. `dune runtest` tests the
exporters. The last command writes `AllFixtures.lean` and `manifest.tsv` into a scratch folder. Compare them
with the stored files before you replace anything; the current compiler prints another total number of qubits
for some programs. The manifest lists which programs are original and which are altered. It is not a list of
proof results.

## Limits

- In `AllFixtures.lean` the OCaml parser and the exporter are trusted. Only the modules that read the files as
  text avoid this.
- The theorems are about ideal circuits on encoded states. They do not cover noise, decoding errors, magic-state
  factories or the distance of a merged code.
- They are about single programs and, in part, about language features. That every output of the compiler is
  correct is not proved here; see [Compile](../../Compile/README.md) for the general theorems and their
  assumptions.
