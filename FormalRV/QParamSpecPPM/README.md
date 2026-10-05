# QParamSpecPPM: specifications and certificates for `.qppm`

QParamSpecPPM states what a `.qppm` program must satisfy and proves the facts the compilation proofs
need. It holds the `.qppm` spec rows and their reader, the relation "this command lowers that one up to
junk on clean inputs" with its composition and approximation forms, the per-gate capsules and gate
dictionary, and the outcome, trace-norm and noise surfaces that a printed spec row carries. The pass
chain in `FormalRV/Descent/Passes` (20 modules imported from here), the paper audits, the Examples and
the Lean `.qppm` emitter `scripts/emitters/EmitQppmExamples.lean` consume it.

The area holds 207 Lean modules in 20 subject folders and no Lean file at the top level; 146 modules
are in the default build. Namespaces did not change in the move: a module at
`Surface/SpecParse.lean` still declares `FormalRV.QParamSpecPPM.SpecParse`. Run
`python scripts/codemap/codemap.py area FormalRV/QParamSpecPPM` for current data.

## Folders, lowest layer first

The folders are dependency layers. A folder imports only folders below it in the layer order, that
is, rows above it in this table. New files go in a folder, never at the top level (AGENTS.md); run
`python scripts/codemap/codemap.py where "<what you are writing>"` to find the folder. No script
enforces the layer order yet; on 2026-10-04 the 124 cross-folder imports had none pointing the
wrong way.

| Folder | Modules (default build) | What it holds | New code that goes here |
|---|---|---|---|
| `Surface` | 18 (15) | `.qppm` spec parser (`SpecParse`), reflection (`FromQppm`), trace-norm, outcome and noise surfaces of a printed row, source `.prog` spec text (`SourceSpecs`), census | Parsers, readers and syntactic walks that state no semantics |
| `Semantics` | 16 (14) | What a row means: `ppmDenote`, `ppmSpecSat_of_resourceLocal`, clean lowering, approximation, approximate spec, outcome and source meaning | Definitions of meaning and their basic algebra |
| `Allocator` | 6 (5) | The stateful allocator `allocCircAt`: structure, contextual channels, loops, branches, scoped interpretation | Facts about the allocator's own state transitions |
| `Certificates` | 13 (13) | Structural and pending-compiler certificates, run dictionary, exact run composition, `FlushCertificate`; note `COMPILATION_APPROXIMATION.md` | Certificate constructors that need no per-gate capsule |
| `GateDictionary` | 10 (10) | Source gate to PPM rotation dictionaries: matrices, Pauli, frame, Rz rule, Pauli exchange | A dictionary entry or a merger exchange lemma |
| `Source` | 3 (3) | Source execution certificates and call substitution | Statements about source execution or elaboration alone |
| `CompilationClauses` | 7 (7) | Meaning of the compilation demands (`CheckedCompilation`, `SemanticCompilation*`) and clause transfer through a certificate | A new compilation demand or the transfer of one clause |
| `ErrorRows` | 4 (0) | The emitted error column: emission, resolution, reflection, probability recurrence | How an emitted `within` bound is computed or compared |
| `Resources` | 8 (0) | The resource column: usage, resource expressions and soundness, `BoundContract` | Resource counting that needs no resource functions |
| `Capsules` | 26 (24) | Per-gate capsules at the allocator boundary: measurement, conditional, rotations, frame closures, H and CX compilation, `Generic*` | One capsule (channel, junk, resources) for one gate kind |
| `AllocatorTransport` | 9 (8) | Allocator results through printed forms: association, normalization, named SSA records, bounded loops, relocation | Proofs that a printed or renamed form allocates the same way |
| `Amplification` | 5 (4) | Operator-norm continuity and contraction bounds of concrete resource maps | An amplification or contraction bound for one map |
| `Regions` | 13 (6) | Interval capsules over fresh VM records: region composition, loops, transport, H regions, error budgets | Composition rules over explicit record intervals |
| `PrimitiveRuns` | 20 (17) | Merged primitive rotation runs, `PrimitiveRun*`, CCX and CZ certificates built from a run | Facts about a run of primitive rotations before scoping |
| `ScopedPackets` | 34 (19) | Packets after the resource scoper: scoped runs, calls, branches, loops, readout, Rz, the packet producer | Packet constructors over the scoped syntax |
| `SpecTransport` | 5 (0) | Transport of a proved source spec to the emitted target row through a packet | Endpoints from a source spec and a packet to the target row |
| `Production` | 6 (0) | Legacy generated-draft frontend; alive only for the emitter's resource route | None |
| `CitedCalls` | 0 | Only the note `CitedCompilation.md` for the retired retained-call framework | None |
| `RecursiveResources` | 3 (0) | Resource functions and recursive resource summaries (`RecursiveResourceExpressions`) | A resource-function or recursion-summary proof |
| `Pins` | 1 (1) | `#guard` pins of the reader and lowering shapes (`Pins.lean`) | Pin, control and regression modules for this area |

Entry points to reuse: `Surface/SpecParse`, `Surface/FromQppm`, `Semantics/ApproximateSpec`,
`Surface/TraceNormSurface` and `Surface/NoiseSurface` for reading a row; `Semantics/CleanLowering`,
`Semantics/LoweringComposition`, `Semantics/Approximation` and `Semantics/ResourceLocal` for lowering
facts; `GateDictionary/GateDictionary`, `Certificates/PendingCertificate`,
`CompilationClauses/CheckedCompilation`.

## Outside the default build

61 modules are not imported by `FormalRV.lean`:

- 3 are built only by `lake build FormalRV.Targets.All`: `Capsules/FrameLeaf`,
  `Semantics/WriterArmVacuity`, `Surface/SourceRowSurface`.
- 47 are reached only from `scripts/emitters/EmitQppmExamples.lean`, which imports `ErrorRows/SpecErrorSurface`,
  `Resources/BoundContract`, `Resources/ResourceExpressions`,
  `RecursiveResources/RecursiveResourceExpressions`, `Surface/ReverseGadgets` and four default-build
  `Surface` readers. They are checked when the emitter runs (`lake env lean --run
  scripts/emitters/EmitQppmExamples.lean`, see `compiler/README.md`); no CI step runs it. This covers all of
  `ErrorRows`, `Resources`, `SpecTransport`, `Production` and `RecursiveResources`.
- 10 are imported only by `FormalRV/Examples/DJ` and `FormalRV/Examples/Grover` modules, which no
  build target includes; build those examples by name to check them.
- `Semantics/InputLocality` has no importer.

CI also builds `FormalRV.QParamSpecPPM.Surface.FromQppm` by name (`.github/workflows/lean_action_ci.yml`).

The retired production-certificate framework (249 modules: `Certified*`, `Cited*`, `Scoped*`,
`Backward*`, `Closed*`, record admission) is in `archive/dead_qparamspecppm_2026_10_04`; see
`archive/README.md`. Do not restore it here; the verified pass chain in `FormalRV/Descent/Passes`
replaces it.

## Where else code goes

- Soundness of a `.prog` -> `.qppm` pass: `FormalRV/Descent/Passes`.
- `.qppm` syntax and ground semantics: `FormalRV/QParamPPM`.
- Check `python scripts/codemap/codemap.py status <path>` before extending a file another session
  may be editing.

## Documents

- `docs/codemap/moves/QPARAMSPECPPM.md`: the folder design, layer order and how files were assigned.
- `docs/codemap/areas.json`: one entry per folder (`QParamSpecPPM/<Folder>`) with its purpose and
  what new code goes there; `docs/codemap/findings.json` for cleanup findings.
- `Certificates/COMPILATION_APPROXIMATION.md` and `CitedCalls/CitedCompilation.md`: proof-path notes
  for the retired framework.
- `docs/design/PROG_TO_QPPM_PASSES.md`: the pass chain whose rows these specs state.
- `docs/design/LOGICAL_NOISE_LOCATIONS.md`: logical noise at the PPM layer, counted by location.
  `Surface/NoiseSurface` reads the noise block whose semantics is
  `FormalRV/Descent/Passes/LogicalNoise.lean`.
- `docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md`: the cleanup decisions for this folder.
