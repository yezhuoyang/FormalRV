# Verified QPPM → QEC resource workflow

`scripts/drivers/CheckQecPlan.ps1` is the public entry point. It exports the existing OCaml compiler's
native plans, then runs the Lean gate directly. Export alone is not certification. Lean and
Dune/OCaml must be available, using the repository's pinned versions.

## Family certificate (default)

From the repository root:

```powershell
./scripts/drivers/CheckQecPlan.ps1 `
  -Source compiler/test/fixtures/translation/NestedDescendingCallee.qppm `
  -Output compiler/_scratch/checked-plans/NestedDescending.lean
```

The resulting `FormalRV.CheckedNativeArtifact.family_files_checked` has type
`NativeFamilyArtifact.Certificate`. It binds:

- Fresh original QPPM text and its independently parsed source.
- The checked exact/formal-renaming/loop-normalization association to the native source.
- The actual QEC text, selected signed code and native plans used by D1/D2.
- D3's automatically constructed family allocation certificate for those same objects.

The generic conclusions are `Certificate.source_parsed`, `source_association`, `target_lines`,
`selected_code`, `local_contracts`, `resources` and `physical_storage`. The latter two derive
four-space bounds and disjoint physical reservations, including packed data blocks, full
encoded ancilla blocks and physical helpers. The physical expression is
`code.n * dataBlocks + code.n * logicalAncillas + physicalHelpers`, using the checked headers.
Code identity and the resource expressions are fields of the same certificate; callers cannot
attach resource evidence for a different source, plan, code or target.

The family resource theorems quantify over natural scalar values, arbitrary natural-valued
tables, and every producer-returned execution at arbitrary syntax/call budgets. The environment
uses the certificate's declared data-family name. No sampled parameter values, desired
inequality, execution history or handwritten call graph is supplied to the family constructor.
Finite `tablemax` has its existing exact semantics. Family mode rejects instance parameters,
tables and budget options instead of silently ignoring them.

This is the resource-scoped contract: QPPM algorithm correctness is assumed. It does not assert
quantum semantic correctness, fault tolerance, expansion completeness, compiler success on
every source, an optimal live-qubit peak, or private service workspace/time. Exhaustion and
refusal do not produce an execution certificate. Decoder/factory private workspace and timing
still require the separate downstream system certificate.

## Validate an existing QEC file

```powershell
./scripts/drivers/CheckQecPlan.ps1 -Source path/to/program.qppm `
  -Qec path/to/program.qec -Output compiler/_scratch/checked-plans/Rechecked.lean
```

`-Qec` is read-only. It must differ from the source, proof output and generated QEC output.
The command freshly exports the source and requires the supplied QEC bytes to match the
certified generated text. This deliberately refuses differently formatted or edited files;
it does not claim an equivalence checker for arbitrary QEC texts. Preparation, operand, code
or resource changes must pass a new check. Both file reads are independently added by the
driver and consumed by the final certificate, through `workflow_source_fresh` and
`workflow_target_fresh`. A hash mismatch is an early rejection only; matching hashes never
replace the kernel-checked equality of the complete texts.

## Explicit instance certificate

```powershell
./scripts/drivers/CheckQecPlan.ps1 `
  -Source compiler/test/fixtures/translation/NormalizationShadowed.qppm `
  -ResourceMode Instance -Parameters @{n=3; qecLoop0=7}
```

Instance mode retains `resource_files_checked` and `physical_qubits_checked`. The certificate
records its exact environment and expansion budgets; it is not a family result. Table values
can be supplied with `-Tables @{tableName=@(3,1,7)}` and are zero outside the supplied entries.
The old `-CheckResources` flag remains an alias for instance mode. A conflicting explicit
family mode is rejected. The command prints the actual certificate mode and checked QEC path.
All relative artifact paths use the caller's current PowerShell location, including after a
directory change; they do not use the process's startup directory.

## Trust and failure boundary

OCaml lowering, its AST exports and its native plans are untrusted evidence. The original
source reader, normalization checks, code/protocol gates and family constructor are checked
in Lean. `#verify_clean` rejects `sorryAx`, custom axioms and unchecked evaluation dependencies;
only Lean's standard axioms are permitted. The executable driver and artifact-reading
elaborators bind filesystem bytes to the strings checked by the kernel. That filesystem and
toolchain boundary is explicit; the theorem is about those strings, not future edits.

The command runs the generated proof directly, because Lake's module cache cannot track
arbitrary external file reads. Re-run the command (or the generated proof directly) after
editing an input artifact. A nonzero exit or a named Lean error is a failed check, even if
the exporter left a `.lean` or `.qec` file behind. An output file's existence is not evidence
of certification. Failure never falls back from family to instance mode.

## Bounded integration regression

`scripts/drivers/TestQecPlanWorkflow.ps1` exercises this same public driver; it is a test runner, not
another verifier. It checks exact, renamed, normalized, recursive, descending-call, arbitrary
table and non-CSS inputs; explicit instance mode; and read-only existing-QEC validation.
The relative-path regression invokes the command from inside `compiler` with relative source,
QEC and output paths.
Negative controls cover preparation, code and operand mutations, a source/QEC mismatch,
family/instance option confusion, and output/input aliasing. It writes a status and per-case
logs under `compiler/_scratch/qec-workflow`. The full example review invokes it.

This is D4 integration. D5's fixed release corpus and proof-pruning gate remain separate.

D4 closure validation (2026-09-19): the generic endpoint and clean-axiom gates pass, and all
16 public-workflow checks pass (ten acceptances, six named refusals). The run resumed after
a concurrent OCaml edit temporarily broke the exporter; the report records that interruption
and preserves the completed acceptance evidence. Local evidence is in
`compiler/_scratch/d4-workflow/results.json` and `compiler/_scratch/d4-endpoint.log`.

D5 uses `scripts/drivers/TestQecRelease.ps1` to run the same public family gate over the fixed
36-positive manifest. It reports selected subsets explicitly and never substitutes instance
checks. See [the release record](D5_RELEASE.md). The public exporter uses compact shared
data; all text, artifact and resource claims remain kernel-checked.
