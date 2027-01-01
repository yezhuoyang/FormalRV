# The R1 back end and the checks of its output

[Compiler proofs](README.md) · [Native plans](NativePlan/README.md) ·
[The pass chain](../../docs/design/QPPM_TO_QEC_PASSES.md)

R1 (`compiler/lib/qppm_to_qec/rules/rules1.ml`) lowers a `.qppm` file to `.qec` in one walk over the source.
`prepare_qec` uses the [proved pass chain](Passes/README.md) instead and falls back to R1 for the optional
passes that only R1 implements (`r1_only` in `compiler/lib/qppm_to_qec/qec_lowering.ml`). R1 is not proved
correct. It is checked file by file: it exports the plan that it followed, and Lean checks that plan against
the source text and the printed `.qec` text. This page describes the stages of R1, what each source
constructor becomes, and what an accepted plan proves.

## Stages

Each stage consumes the result of the stage before it. Loops and gadget calls are kept throughout: no stage
expands a loop or inlines a call.

| Stage | What it guarantees | OCaml |
|---|---|---|
| 1. Names | Parameters, codes, gadgets and the formals of a gadget are unique. No name uses the reserved prefix `rv_` | `Qppm_admission.check_names` |
| 2. Scope | A callee does not read a local variable of its caller. Shadowed loop binders are renamed | `Qppm_admission.normalize` |
| 3. Effects | For each gadget, a conservative set of the records and prepared ports that it may write | `Qppm_admission.analyze` |
| 4. Code | The supplied code is the one the source selects, with its signs. Its declaration is well formed | `Qppm_admission.select`, `Code.check_wf` |
| 5. Protocols | Each leaf gets a local plan: the protocol and its demand in four spaces (physical ancillas, logical ancillas, syndrome bits, records), before any address is chosen | `Local_plan` |
| 6. Summaries | A callee is summarized by its signature and four widths. A width must not depend on the addresses at which the call is placed | `Call_summary` |
| 7. Allocation | Every resource gets a band. A loop gets a pitch per space, so that its trips do not overlap | `Resource_frame`, `Rules1` |
| 8. Final file | The data width agrees with the declarations. No call or loop binder changes a global register size. Every index has a declared variable | `Qec_data_capacity.admit`, `Qec_global_capacity.validate`, `Qec_scalar_scope.validate` |

The types `named`, `scoped`, `analyzed` and `selected` of `Qppm_admission` are opaque. The effect table
therefore always belongs to the source that is lowered, and a sign change in the code cannot go unnoticed.

Two mistakes show why stages 1 and 8 exist. A gadget `choose(x, x)` with a repeated formal has resource
formulas without a single meaning. A call that binds a name used by a global register size can make the
register look smaller, so that later passes maintain fewer code blocks than are live.

## Source constructors

`NativePlanCoverage.checkFile` checks every node of the plan. Its theorem `source_children` gives the
complete list of source children of a node, and `emission` gives the checked form of its output. So no part
of the source is dropped without a trace. Further checks strengthen the same plan.

| Constructor | Output | Further checks |
|---|---|---|
| `Nop` | `Skip`, with the state unchanged | |
| `App` | The two parts in order. A `Skip` may disappear | equal states at the seam |
| `ForRange`, `ForRangeH` | One ascending loop, body once | `NativePlanReservations.loopCheck` with `pitch_bound`, `NativePlanRecords.loopCheck` |
| `ForRangeDown` | An ascending counter and a one-trip loop that binds the descending index | both bounds and the counter expression |
| `Ite` | The selected branch when the predicate is constant, else two loops of zero or one trip | the predicate and its complement |
| `Cond` | A guard around the complete body, or a conditional frame | `NativePlanRecords.readCheck` for the selector |
| `Embed` | The body, with the data offset added to every operand | `NativePlanOperands.placementCheck` |
| `Call` | One call with the source arguments and seven hidden arguments | `NativePlanCalls.localCheck` with `hidden_values`, `checked_cursor`, `checked_widths` |
| `MeasP`, `Meas` | The complete surgery protocol | `NativePlanMeasurements.bodyCheck` |
| `PrepMagic` (T, CCZ, Y+) | Allocation of the logical ports, then the delivery or the preparation | `NativePlanReservations.preparationCheck` |
| `PpmRot` | One retained rotation with its bands ([rotation contract](ROTATION_CONTRACT.md)) | `NativePlanMeasurements.rotationCheck` |
| `FrameP` | One frame instruction | `NativePlanOperands.operandsCheck` |
| `FrameC` | Refused by R1: the constructor does not carry its signed angle | |
| `Gate`, `Rot` | Refused by R1: these are lowered from `.prog` to `.qppm` first | |

R1 also lowers `CondNot` (`when !c[k]:`), `ParityC` (a parity of records) and the preparation of an AutoCCZ
state. The plan check has no rule for these three, so a program that uses one has no accepted plan.

When a scope or a binder was renamed in stage 2, Lean checks the renaming too:
`SourceFormalRenaming.checkFile` for formals, `SourceNormalization.checkFile` for formals and loop binders.
`SourceLoopNormalization.index_value` proves that every index keeps its value.

## Local protocol contracts

`NativeLocalContracts.ofChecks` turns the accepted checks into one contract per plan node and one per file.
Each conclusion holds for every value of the parameters.

| Protocol | What the contract states | Theorem |
|---|---|---|
| Measurement, plain or guarded | The body reads as the eight-instruction surgery protocol (`SurgeryEmission`): one helper prepared in \|+⟩, the merge, the extraction, both decodes and the split, on bands that match | `NodeContract.measurement_body`, `NodeContract.guarded_measurement`; `Certificate.cursor_bounds` for the reserved widths |
| T, Y+, CCZ | The allocation is followed by the delivery of the same species, on 1, 1 and 3 logical ports | `NodeContract.preparation`, `NodeContract.preparation_demand` |
| Rotation | The four band endpoints are those of the source, shifted to the allocated base | `NodeContract.rotation` |
| Frame, plain or conditional | The four resource cursors do not move | `NodeContract.frame` |
| Extraction | Workspace and records have width (distinct parent blocks) · d · (number of checks) | `Contract.extraction_demand` |

A logical port occupies a full code block, so its cost in physical qubits is the code's `n`. The merged
codes that a measurement declares have unique names, different from the base code
(`CodeSelection.merged_unique`), and they are canonical products of one helper with the parents. The contract
claims no geometry and no distance for them.

## From the file to its resources

`NativeFamilyArtifact.Certificate` is the endpoint. It joins, for one source text and one `.qec` text:

- the source text parses to the source (`Certificate.source_parsed`), and every significant line of the
  `.qec` text is the line that the Lean renderer prints for the target (`Certificate.target_lines`);
- the code is the selected one (`Certificate.selected_code`), and the local contracts hold
  (`Certificate.local_contracts`);
- for every parameter environment, the expansion of the program allocates inside the declared widths, with
  disjoint bands (`Certificate.resources`), and the logical and physical bands fit one physical register
  without overlap (`Certificate.physical_storage`).

`NativeResourceAudit` gives the last point in a simpler way, at one parameter environment only: it expands
the calls and loops and checks the four widths. The quantum meaning of a pair of files is a separate
certificate, described in [ARTIFACT_CERTIFICATES.md](ARTIFACT_CERTIFICATES.md).

## Check a file

From the repository root, with the compiler built:

```sh
compiler/_build/default/bin/export_plan.exe INPUT.qppm OUTPUT.lean LEAN.NAMESPACE
lake env lean OUTPUT.lean
```

`export_plan` compiles the source with R1 and refuses a result with an unresolved producer or a lost
operation. It writes the `.qec` text and a Lean file with the plan and its proof obligations. The export
proves nothing by itself: the certificate exists when Lean accepts the file. `--compact` as a fourth argument
writes the same plan with shared subterms.

[Examples/LocalProtocols](../Examples/LocalProtocols) holds two exports, one for the lifted-product code LP2,
and `Audit.lean` derives their contracts. It also checks refusals: an ambiguous merged type, a changed sign
or support, a wrong magic species and a shortened output band.
[Examples/CompilerExport](../Examples/CompilerExport/README.md) holds the controls of the single checks
(`NativePlanCoverageControls`, `NativePlanOperandControls`, `NativePlanMeasurementControls`).

The OCaml tests of these stages run with `dune build @test/FOLDER/runtest-NAME` in `compiler/` for `test/FOLDER/NAME.ml`. The names are
`source_passes`, `code_selection`, `measurement_manifest`, `call_summary_pass`, `lowering_plan`,
`compact_plan`, `global_capacity`, `embedded_scope` and `qec_lowering_contracts`.

## Limits

- There is no theorem about R1 for all inputs. Each statement is about one accepted file.
- The plan certificate is structural and about resources. It is not a proof of quantum equivalence.
- An index order that the checker cannot decide stays an obligation, or the file is refused.
- In a loop, the compiler keeps a port from before the loop when the body does not prepare that port. The checker does
  not know this rule and refuses the plan. So `Examples/ResourceComposition/Loop.lean` holds the plan of an older
  compiler, where such a port is uncertain.
- A plan is exported for one code only: R1 refuses to export a plan for a layout with several codes.
- The widths in a `.qec` file bound addresses. They say nothing about time, gates, decoders or factories:
  those are counted in the `.sysprog` stage.
