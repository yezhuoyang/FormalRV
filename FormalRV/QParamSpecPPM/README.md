# QParamSpecPPM: specifications and certificates for `.qppm`

QParamSpecPPM states what a `.qppm` program must satisfy and proves the facts the compilation proofs
need. It holds the `.qppm` spec rows and their reader, the relation "this command lowers that one up to
junk on clean inputs" with its composition and approximation forms, the per-gate capsules and gate
dictionary, and the outcome, trace-norm and noise surfaces that a printed spec row carries. The pass
chain in `FormalRV/Descent/Passes`, the paper audits and the Examples consume it.

The folder is flat: 455 Lean modules, 146 of them in the default build, 2 more only in
`FormalRV.Targets.All`, and 307 in no build target. Run
`python scripts/codemap/codemap.py area FormalRV/QParamSpecPPM` for current data.

## The default-build library (146 modules)

A name pattern below means the default-build members of that family; some members of `Primitive*`,
`Allocated*`, `Source*`, `Scoped*` and `*Capsule*` are off-target.

- Spec rows and reader: `SpecParse` (the `.qppm` spec surface), `FromQppm` (reflection of parsed
  files), `Spec` (counted resources of a ground PPM program), `SpecSyntaxEquality`, `SourceSpecs`
  (the source `.prog` spec blocks carried as text), `Pins`, `Census`.
- Lowering relations: `CleanLowering`, `LoweringComposition`, `Approximation`, `ResourceLocal`
  (`ppmSpecSat_of_resourceLocal`), `Obligation` (`ppmDenote`), `ApproximateObligation`,
  `CertifiedObligation`, and the `Approximate*` family (spec, outcomes, region composition,
  source compilation).
- Surfaces of a printed row: `TraceNormSurface` (`within ||Tr_anc(.)||_1 <= E`), `NoiseSurface`
  (the global noise block), `OutcomeErrorSurface`, `OutcomeErrorEmission` and the other `Outcome*`
  files, `ProbabilityBudgetExpression`, `SynthError`, `CompilationChecks`, `CheckedCompilation`.
- Per-gate certificates: `GateDictionary*`, `*Capsule*` (`Generic{Frame,Quarter,T}Capsule`,
  `MeasurementCapsule`, `ConditionalCapsule`, `BuiltinRotationCapsules`, `XRotationCapsules`),
  `Generic*`, `Primitive*` (rotations and runs), `RzDictionary`, `RunDictionary`, `FrameDictionary`,
  `*FrameClosure`, `CXCompilerSyntax`, `CXCompilerCertificate`, `HCompilation`,
  `HCompilerCertificate`.
- Pending compiler, allocation and scoping: `Pending*`, `Allocated*`, `AllocatorStructure`,
  `Named*Allocation`, `ScopedInterpretation`, `ScopedProductionCore`, `ScopedCheckedRun*`,
  `ScopedRun*`, `ScopedProgram*`, `Source*` (execution and substitution), `FlushCertificate`.

## Entry points to reuse

- `SpecParse`, `FromQppm`, `ApproximateSpec`, `TraceNormSurface`, `NoiseSurface` for reading and
  meaning a spec row.
- `CleanLowering`, `LoweringComposition`, `Approximation`, `ResourceLocal` for lowering facts.
- `GateDictionary`, `PendingCertificate`, `CheckedCompilation`, `ScopedProductionCore`.
- `FormalRV/Descent/Passes` imports 20 modules from here; `python scripts/codemap/codemap.py module
  FormalRV/Descent/Passes/<file>.lean` shows the imports of one pass module.

## Where new code goes

- New `.qppm` spec syntax, spec-row meaning and per-gate certificates: a new or existing
  default-build file here, imported from `FormalRV.lean`.
- Soundness of a `.prog` -> `.qppm` pass: `FormalRV/Descent/Passes`.
- `.qppm` syntax and ground semantics: `FormalRV/QParamPPM`.
- Run `python scripts/codemap/codemap.py where "<what you are writing>"` and `status <path>` first;
  `NoiseSurface.lean` is claimed by a live session.

## Not built: the retired production-certificate framework

The 307 off-target modules are a Lean-side compiler-correctness framework from September (certified
packets, retained "cited" calls, guarded and backward production, SSA access, record allocation,
resource columns). By name family: `Certified*` 55, `Cited*` 44, `Scoped*` 34, `Guarded*` 23,
`Closed*` 18, `Production*` 14, `Resource*` 9, `Backward*` 7, `Access*` 5, `Binary*` 4, and smaller
families. Its main consumer is an archived audit lane,
`archive/CompilationApproximation_2026_09_05` (see `archive/README.md`); the verified pass chain in
`FormalRV/Descent/Passes` replaces it.

Some off-target modules are still read:

- `scripts/EmitQppmExamples.lean` (the Lean `.qppm` emitter) imports `SpecErrorSurface`,
  `BoundContract`, `ResourceExpressions`, `RecursiveResourceExpressions` and `ReverseGadgets`.
- `FormalRV/Examples/Grover` and `FormalRV/Examples/DJ` import some framework modules.

Do not extend a `Certified*`, `Cited*`, `Scoped*`, `Closed*` or `Production*` family without checking
`python scripts/codemap/codemap.py status <path>` and the findings in `docs/codemap/findings.json`.

## Documents

- `COMPILATION_APPROXIMATION.md` and `CitedCompilation.md`: proof-path notes for the retired framework.
- `docs/design/PROG_TO_QPPM_PASSES.md`: the pass chain whose rows these specs state.
- `docs/design/LOGICAL_NOISE_LOCATIONS.md`: logical noise at the PPM layer, counted by location.
  `NoiseSurface` reads the noise block whose semantics is `FormalRV/Descent/Passes/LogicalNoise.lean`.
- `docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md`: the cleanup decisions for this folder.
