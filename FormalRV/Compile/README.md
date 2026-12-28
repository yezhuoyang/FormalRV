# Compile: proofs about the compiler's lowering passes

[FormalRV](../../README.md) · [Compiler](../../compiler/README.md) · [.qppm → .qec design](../../docs/design/QPPM_TO_QEC_PASSES.md) · [.qec → .sysprog design](../../docs/design/QEC_TO_SYS_PASSES.md) · [Code map](../../docs/codemap/README.md)

The OCaml compiler lowers `.qppm` to `.qec` (`compiler/lib/qppm_to_qec`) and `.qec` to `.sysprog`
(`compiler/lib/qec_to_sys`). This folder holds the Lean side of both: rules for each pass with
soundness theorems that compose end to end, and translation validation that checks one emitted file
against its source. There are two groups of proofs.

- The proofs of the default compiler: [Passes/](Passes/README.md), the `.qppm` → `.qec` pass chain proved
  pass by pass (twin of `compiler/lib/qppm_to_qec/lower_*.ml`), and [SysPasses/](SysPasses/), the soundness
  of the checkers of the staged `.qec` → `.sysprog` compiler (twin of `compiler/lib/qec_to_sys/sysc_*.ml`).
  New pass proofs go to one of these two folders.
- The certificates of single files that the back ends R1 (`compiler/lib/qppm_to_qec/rules1.ml`) and R2
  (`compiler/lib/legacy_r2/rules2.ml`) print. R1 is the fallback for the optional passes that the pass chain
  does not implement (listed in the [compiler README](../../compiler/README.md)). R2 is kept for tests
  and tools. The reader (`Artifact/`) and the native-plan checks (`NativePlan/`) are in use. The R2
  certificates (`System/`) and the scope-aware mirror of the R1 walk (`Lowering/Scoped/`,
  `Lowering/RecordCompiler/`) are not extended.

All quantum results are ideal: projective measurements, no noise, no decoder accuracy, no claim of
fault-tolerant distance. Whether a listing fits its machine is checked separately, by
[QParamSpecSys](../QParamSpecSys/README.md) in Lean and by the OCaml resource VM ([ftq_vm](../../ftq_vm/README.md)).

## Example

The `.qppm` gadget `mz` of the [primer](../Examples/Primer/README.md) measures a qubit and resets it:

```
gadget mz(q0, cb):
  measure Z q[q0] -> c[cb]
  when c[cb]:
    frame X q[q0]
```

Pass L4 selects the lattice-surgery template for the measurement and L5 lays it out; the result is the
eight-statement block `alloc`, `prepare |+>`, `alloc`, `merge`, `extract`, `decode`, `decode`, `split`
shown in the [`.qec` example](../QParamQEC/README.md#example), followed by the `frame`. The output is
correct for three reasons, each proved in Lean:

1. The rule is sound. `surgeryBlock_measures` in [Passes/SurgeryTemplate.lean](Passes/SurgeryTemplate.lean)
   proves from the per-statement semantics `QecSemantics`, for a state in the codespace of every parent
   block and under the code model's laws, that in branch $`b`$ the block leaves
   $`M_b \rho M_b`$ with $`M_b = \frac12(I + (-1)^b \bar P)`$ for the logical product $`\bar P`$, writes $`b`$ in
   every connection bit of its records and releases the helper; `compile_sound`
   ([Passes/EndToEnd/EndToEnd.lean](Passes/EndToEnd/EndToEnd.lean)) composes the rules over whole programs.
2. The printed file is the rule's output. `validateProgram` decides this for a source and printed pair, and
   `compile_sound_program` ([Passes/Validate/Validate.lean](Passes/Validate/Validate.lean)) turns its `true`
   into the theorem.
3. The hypotheses hold at the parameter point. For a certified code block, `compile_sound_certified`
   ([Passes/Certify/Certify.lean](Passes/Certify/Certify.lean)) reduces every hypothesis except the code
   certificate to the computations `validateProgram`, `operandsB` and `qokB`.

On the system side, `resource_sound` in [SysPasses/Chain.lean](SysPasses/Chain.lean) combines the verdicts
of the staged checkers at one parameter point: every demanded kind of work is executed, dependent
operations are ordered in time, every operation ends within the declared span, and ancilla bands are
disjoint. The links that rest on the OCaml (reading a listing unit as the model) are its hypotheses.

## Layout

| Folder | What it holds |
|---|---|
| [Passes/](Passes/README.md) | The `.qppm` → `.qec` chain: hygiene, desugaring, selection, the optional fusion and readout passes, layout (resolution and allocation), per-statement `.qec` semantics (`QecSemantics`), the end-to-end, validation and certification theorems. |
| [SysPasses/](SysPasses/) | The `.qec` → `.sysprog` checkers: the system-call judgement (`Syscall`), scheduling (`Reorder`, `SyscallOrder`, `Capacity`), allocation (`Layout`, `Allocation`), records (`Records`), census, keep, order, spans, trips and monotone trip ends, controlled ladders (`Ladder`), certificates of the symbolic prover (`Certificate`, `ProverFacts`), and `Chain`. `All.lean` imports every module; each module's header names its OCaml checker, and §7 of the design lists the results. |
| `Code/` | Signed and addressed Pauli matrices, the stabilizer code declaration, GF(2) rank certificates, exact encoders. |
| `CodeBlock/` | Certified code blocks and their encoders (`CertifiedCodeBlock`), logical encoder search. |
| `Preparation/` | Ideal Kraus models of T, Y and CCZ magic-state preparation and delivery. |
| [Injection/](Injection/README.md) | Exact channels of magic-state injection and quarter rotations (`Canonical/`), and the instruments they induce on selected data (`Selected/`). |
| [Register/](Register/README.md) | Register layouts and observation charts (`Block/`, `Cursor/`, `Disjoint/`, `Encoded/`, `Inventory/`, `Logical/`, `Partial/`, `Signed/`). |
| [Execution/](Execution/README.md) | Independent source and target execution views, their matching and transport to encoded states, with guarded, dynamic, parametric and preparation replay (`Guarded/`, `Dynamic/`, `Parametric/`, `Preparation/`). |
| `Artifact/` | Total reader and renderer of emitted `.qppm`/`.qec` text (`ArtifactRead`, `ArtifactText`) and the commands that embed a file as Lean data (`artifact_qec_def`). |
| [NativePlan/](NativePlan/README.md) | Admission of the plan the OCaml R1 walk exports against its source and emitted text, and the resource certificates built on it (`Resource/`); `NativeFamilyArtifact` is the public endpoint. |
| `Validation/` | Translation validation of one emitted R1 surgery block and the call-frame algebra it is stated over. |
| `Admission/` | Lean twins of the OCaml admission checks named in emitted certificates: scope, families, capacities, the recursion contract. |
| `Source/`, `Target/` | The source side (`.qppm` scope, fuel, renaming, composition) and the target side (`.qec` composition, continuation, sparse replay). |
| `SyntaxComparison/`, `FileCertificate/`, `Index/` | Structural comparison of a lowering result with emitted syntax, whole-file certificates, natural-number index normal forms. |
| `Extraction/` | Syndrome extraction and maintenance checks: direct, scheduled, signed and contracted extraction, storage bands, decoder resources. |
| [Lowering/](Lowering/README.md) | The Lean reference of the R1 lowering walk (`Walk/`, `Calls/`, `Loops/`), record and resource facts that `NativePlan/` also uses (`Records/`, `Resources/`), and the scope-aware mirror (`Scoped/`) with its record-compiler receipts (`RecordCompiler/`), which is not extended. New pass proofs go to `Passes/`. |
| `System/` | Not extended: R2 protocol-block certificates (`Protocol/`) and physical execution certificates (`Physical/`); new system-layer proofs go to `SysPasses/`. |

`Code/`, `CodeBlock/`, `Preparation/`, `Register/` and `Execution/` serve both groups:
`Passes/` imports from each of them.

Do not add files at the top of this folder; a new module goes in the subject folder that
`python3 scripts/codemap/codemap.py where "<subject>"` names. A declaration namespace keeps its name when a
file moves, so it need not match its folder.

The documents in this folder:

| Page | Subject |
|---|---|
| [PASS_ARCHITECTURE.md](PASS_ARCHITECTURE.md) | The R1 back end and the checks of its output: stages, source constructors, local protocol contracts, resources |
| [ARTIFACT_CERTIFICATES.md](ARTIFACT_CERTIFICATES.md) | Certificates that relate the text of a `.qppm` file and the text of its `.qec` output |
| [ROTATION_CONTRACT.md](ROTATION_CONTRACT.md) | The exact contract of a symbolic rotation and its checker |
| [RESOURCE_CONTRACT.md](RESOURCE_CONTRACT.md) | What a system lowering has to print for the resource model, the service ports, and the theorems about one listing |

## Entry points

- `compile_sound` ([Passes/EndToEnd/EndToEnd.lean](Passes/EndToEnd/EndToEnd.lean)); over several code
  families `compile_soundM`, `compile_sound_frontPasses` (with the optional passes) and `compile_soundM_multi`.
- `compile_sound_certified` ([Passes/Certify/Certify.lean](Passes/Certify/Certify.lean)) and
  `compile_sound_certifiedM` ([Passes/Certify/CertifyM.lean](Passes/Certify/CertifyM.lean)).
- `resource_sound` and `unit_resource_sound` ([SysPasses/Chain.lean](SysPasses/Chain.lean)); `check_runs`
  ([SysPasses/Syscall.lean](SysPasses/Syscall.lean)); `checkTree_sound` ([SysPasses/Certificate.lean](SysPasses/Certificate.lean)).
- `ArtifactRead.target` and `ArtifactRead.source` ([Artifact/ArtifactRead.lean](Artifact/ArtifactRead.lean)).
- `NativeFamilyArtifact` ([NativePlan/NativeFamilyArtifact.lean](NativePlan/NativeFamilyArtifact.lean)).

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.Compile.Passes.EndToEnd.EndToEnd FormalRV.Compile.Passes.Certify.Certify
LEAN_NUM_THREADS=2 lake build FormalRV.Compile.SysPasses.All
```

Both are part of the default target. Most of the certificates of single files are built by the default target
or by `FormalRV.Targets.All` through the compiler-export fixtures
([Examples/CompilerExport](../Examples/CompilerExport/README.md)); a few modules of `System/Physical`,
`Extraction` and `Lowering` are outside every target
([outside_targets.txt](../../docs/codemap/outside_targets.txt)). To validate an emitted pair, follow
[compiler/examples/README.md](../../compiler/examples/README.md): `export_lean.exe` writes the parsed source,
target and certificate obligation as a Lean file, which `lake env lean` checks. The OCaml checkers that
`SysPasses` proves sound run inside `qec_sys_staged.exe` in a default compilation.
