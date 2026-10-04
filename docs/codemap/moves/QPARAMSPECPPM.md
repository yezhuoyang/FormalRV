# Planned move: subject folders for `FormalRV/QParamSpecPPM`

Status: **designed, not applied.** 244 of the dead modules this design listed as retirement candidates were archived on 2026-10-04 (archive/dead_qparamspecppm_2026_10_04); move.py skips mapping rows whose source no longer exists. Files claimed by formalrv-46 stay flat until released.

Status: **designed, not applied.** The repository was not modified. Measured on the working tree and on the
code-map index built 2026-10-04 09:02 (head `3830e413`). Re-run `design.py`, `validate_mapping.py`,
`pairs_from_index.py` and `refs_report.py` before applying, because files may have been added since.

The 458 files (455 Lean, 3 Markdown) split as follows:

| Group | Files | What happens |
|---|---|---|
| Moved now (`mapping.tsv`) | 352 (350 Lean, 2 Markdown) | go to 21 folders, one nesting level |
| Retirement candidates | 81 | stay at the root and are not moved. They have no importer outside `archive/` and no script names them (step 1) |
| Claimed by formalrv-46 | 24 | stay at the root until the owner agrees. `eventual.tsv` gives their folders |
| `README.md` | 1 | stays as the directory index. Its file map needs rewriting after the move |

Namespaces do not change. Only module names change: import lines, and the strings that name a module or a path.

## Step 1: modules nothing uses any more

The scan covered every Lean file outside `archive/`, tracked and untracked. That includes `FormalRV.lean`, all of
`FormalRV/**` and `scripts/**/*.lean`. It also covered every text file in `scripts/`, `compiler/` (except `_scratch`
and `_build`), `ftq_vm/`, `.github/`, `docs/`, and the `.py`, `.ps1`, `.json` and `.md` files under `FormalRV/**`.

- **81 retirement candidates** have no importer and no reference from any executable file. None is in the root
  build, and all are tracked, so a deletion can be recovered from git. Only two have any prose mention:
  `LocalGateMergeForms` (`docs/design/CCZ_SELECTION_PASS.md:33`) and the code-map curation files.
  The full list is in `stays.tsv` (reason "retirement candidate") and in `retire.json` under `candidates`.
- **168 more modules (the second wave)** are imported only by candidates, or by other second-wave modules. They
  become importer-free once the candidates go. They are `retire.json` → `wave2`, and they include 3 claimed
  files: `PrimitiveRunBackward`, `PrimitiveRunContraction` and `PrimitiveRunPacket`. The design still gives
  second-wave modules a target, as the task requires. Nearly all of them land in `RecordAdmission` (16 of 16),
  `CitedCalls` (66 of 66 Lean files), `Production` (48 of 54) and `SpecTransport` (8 of 13).
- **Recommended order:** retire the 81 candidates and the 165 unclaimed second-wave modules first, then move.
  - The move then covers **161 Lean files plus 2 notes**, not 352. `RecordAdmission` and `CitedCalls` are never
    created, which leaves 19 folders.
  - The 24 claimed files join later.
  - After both retirements and the move, the area holds 185 live modules plus the claimed files.
  - `Production` keeps 6 live modules: ProductionDraft, ProductionCompile, ProductionDraftStructure,
    ProductionFrontend, ProductionFrontendSpec and ProductionSavedFrontend. They stay alive only because
    `scripts/EmitQppmExamples.lean` imports `RecursiveResourceExpressions`, which reaches them through
    ResourceFunctionComposition → ResourceFunctionCalls → ProductionSavedFrontend.

## Folders (dependency layers)

The folders are dependency layers: a folder imports only folders above it in this table. Measured over the 809
import edges inside the area in the index `edges` table:

- **0 two-way pairs** among the new folders.
- **The folder graph is acyclic.** There are 230 cross-folder edges and none points upward.
- **It also holds after the claimed files move.** With the 24 claimed files at their `eventual.tsv` folders there
  are still 0 two-way pairs, and no pair with the root either.
- **It holds if the candidates are kept.** Placing them at their `eventual.tsv` folders also gives 0 two-way pairs.
- **The 5 remaining pairs involve the root only.** While the claimed files sit at the root, they pair it with
  Capsules, Certificates, GateDictionary, PrimitiveRuns and ScopedPackets. The cause: `FlushCertificate`,
  `Generic*`, `PrimitiveRun*` and `ScopedRun*` lie in the middle of the dependency chain. This has no effect on
  the build.

Column key: *Now* = files moved by `mapping.tsv` (in brackets: root-build files); *Live* = Lean files left after the
second-wave retirement; *Later* = claimed files that join once released.

| # | Folder | Now | Live | Later | Purpose | New code that belongs here |
|---|---|---|---|---|---|---|
| 1 | `Surface` | 16 (14) | 16 | 1 | Spec-language text and artifact readers: the `.qppm` spec parser, reflection of parsed files, the trace-norm, outcome and noise surfaces of a printed row, the source `.prog` spec text, the census walks and the name of the emitter pipeline. | Parsers, readers, reflection commands and syntactic walks over `.qppm` or spec text that state no semantics. |
| 2 | `Semantics` | 16 (14) | 16 | 0 | What a spec row means: `ppmDenote`, resource-local lowering and `LowersUpToJunk`, clean lowering, approximation, approximate spec, outcome and source meaning, and continuity of Born reads. | Definitions of what a row or a lowering means, and their basic algebra, with no compiler or allocator in them. |
| 3 | `Allocator` | 6 (5) | 6 | 0 | The real stateful allocator: structural equations of `allocCircAt`, its contextual channel representation, loops, branches, scoped interpretation and uniform widths. | Facts about the allocator's own state transitions and cursor. |
| 4 | `Certificates` | 12 (12) + note | 12 | 1 | Structural and pending-compiler certificate trees: structural approximation, exact loops, the pending compiler's capsules and certificates, the run dictionary, exact run composition and certified obligation transfer. Also holds `COMPILATION_APPROXIMATION.md`. | Certificate constructors over the pending compiler that need no per-gate capsule. |
| 5 | `GateDictionary` | 10 (10) | 10 | 0 | Dictionaries from source gates to PPM rotations: gate matrices, Pauli and frame dictionaries, the Rz rule, and signed and symbolic Pauli exchange for the merger. | A dictionary entry for a source gate, or a merger exchange lemma. |
| 6 | `Source` | 3 (3) | 3 | 0 | Source-side execution certificates and call substitution through loops and calls. | Statements about source execution or elaboration alone. |
| 7 | `CompilationClauses` | 7 (7) | 7 | 0 | Meaning of the eight compilation demands (`CheckedCompilation`, `SemanticCompilation*`), and transfer of outcome and classical clauses through a compiler certificate. | A new compilation demand, or the transfer of one spec clause through a certificate. |
| 8 | `ErrorRows` | 9 (0) | 4 | 0 | The emitted error column of a row: error-row emission, definition calls in bounds, resolution, reflection, the probability recurrence and input congruence. | Lemmas about how an emitted `within` bound is computed, resolved or compared. |
| 9 | `Resources` | 13 (0) | 8 | 0 | The resource column of a row: instruction usage, resource expressions and their soundness, authored and generated columns, `BoundContract` (same-file body binding), and retained-call resource execution. | Resource counting over scoped PPM that needs no resource functions. |
| 10 | `Capsules` | 18 (16) | 18 | 8 | Per-gate physical capsules at the allocator boundary: measurement, conditional, built-in and X rotations, frame closures, H and CX compilation, resource commutation, the H correction table and the X frame leaf. | One capsule (channel, junk and resource contract) for one gate kind. |
| 11 | `AllocatorTransport` | 10 (8) | 9 | 0 | Carries allocator results through printed forms: sequence association, statement normalization, named SSA records (quarter, T, CX, H), bounded loops, and relocation by address. | Lemmas showing that a printed, renamed or reassociated form allocates the same way. |
| 12 | `Amplification` | 5 (4) | 5 | 0 | Operator-norm continuity and contraction bounds of concrete resource maps: reset chains, T resources, and quarter and T ceilings. | An amplification or contraction bound for one resource map. |
| 13 | `Regions` | 16 (6) | 13 | 0 | Interval capsules over fresh VM records: sequential, approximate and guarded region composition, region loops and transport, H regions and layers, conditional approximation and region error budgets. | Composition rules over explicit record intervals. |
| 14 | `PrimitiveRuns` | 13 (10) | 13 | 7 | Merged primitive rotation runs: single primitive-rotation contracts, intervals, relocation, placed items, checked source runs and their run-certificate producer, and the CCX and CZ certificates built from a run. | Facts about a run of primitive rotations before resource scoping. |
| 15 | `ScopedPackets` | 40 (15) | 30 | 7 | Compilation packets after the resource scoper: scoped runs, calls, branches and loops; measurement, readout and Rz packets; the structural packet producer and its bounds. | Packet constructors that mention the scoped syntax (`inlineCallsScoped`). |
| 16 | `SpecTransport` | 13 (0) | 5 | 0 | Transport of a proved source spec to the emitted target row through a packet: exact and approximate spec transport, postcondition locality, the clean comparison witness, guarded and outcome transport, and the produced-spec endpoint. | Endpoints that take a source spec and a packet to the target row. |
| 17 | `RecordAdmission` | 16 (0) | 0 | 0 | Legacy: record SSA, definite assignment (`Access*`), scoper continuations and record-allocation admission. Every module is second-wave dead. | None. Retire it with the second wave. |
| 18 | `Production` | 54 (0) | 6 | 0 | Legacy generated-draft frontend producer (`Production*`, `Guarded*`, `Closed*`, `Backward*`, `Selected*`). | None. The live members serve only the Lean emitter's resource route. |
| 19 | `CitedCalls` | 66 (0) + note | 0 | 0 | Legacy retained-call certificates (`Cited*`, `Certified*`). Also holds `CitedCompilation.md`. | None. Retire it with the second wave; the note goes to `archive/` with the retired lane. |
| 20 | `RecursiveResources` | 6 (0) | 3 | 0 | Resource functions and recursive and binary-recursive resource summaries of saved artifacts. Includes `RecursiveResourceExpressions`, which `scripts/EmitQppmExamples.lean` imports. | A resource-function or recursion-summary proof. |
| 21 | `Pins` | 1 (1) | 1 | 0 | `#guard` pins of the reader and lowering shapes (`Pins.lean`). | Pin, control and regression modules for this area (`RecordAllocationRegression` would go here if it were kept). |

In-file `#verify_clean` lines are common across the library and do not make a module a test. `Pins` is the only
pure pin module.

### How files are assigned

`design.py` holds the ordered basename regexes (first match wins) and a short override table. Exceptions to the
name families, each forced by the layer order:

| Module(s) | Goes to | Why |
|---|---|---|
| `CCXCompilerSyntax`, `CCXCompilerCertificate`, `CZCompilerCertificate` | `PrimitiveRuns` | They import `PrimitiveRunCompiler` |
| `ClosedScopeSpine`, `ClosedScopeContinuation` | `RecordAdmission` | Scoper syntax below the record checks |
| `ScopedGuardedLoop*` | `Production` | Guarded loops |
| `GuardedSpecTransport`, `GuardedOutcomeTransport` | `SpecTransport` | Spec and outcome transport |
| `CliffordRunContraction`, `PrimitiveAmplificationBounds`, `DescendingBounds` | `ScopedPackets` | They import scoped packets |
| `ConditionalResourceContraction`, `TResourceContraction`, `ErrorBudgetComposition` | `Regions` | They import region composition |
| `RecordedReadout`, `SourceSequenceAssociation`, `SourceRunGrouping`, `TargetSequenceCut` | `ScopedPackets` | They import scoped packets |
| `ProbabilityBudgetExpression` | `Semantics` | Imports `ApproximateOutcomes` |
| `AssociatedAllocationSummary` | `CitedCalls` | Imports `CitedAllocationSummary` |

## Stays

| File(s) | Count | Reason | Eventual folder |
|---|---|---|---|
| `NoiseSurface` | 1 | Claimed in owners.json (formalrv-46; pending noise-block reader) | `Surface` |
| `FlushCertificate` | 1 | Claimed per the task (formalrv-46). Tracked and locally modified | `Certificates` |
| `Generic{FrameCapsule,QuarterCapsule,QuarterSupport,RotationAllocation,TAllocation,TCapsule,TLayout,TSupport}` | 8 | Claimed per the task. Untracked | `Capsules` |
| `PrimitiveRun{Allocation,Amplification,Certificate,Compiler,Frame,Region,Resources}` | 7 | Claimed per the task. Untracked | `PrimitiveRuns` |
| `PrimitiveRun{Backward,Contraction,Packet}` | 3 | Claimed per the task. Untracked and second-wave dead | `ScopedPackets` |
| `ScopedRun{Accounting,Allocation,Intervals,Positions}` | 4 | Claimed per the task. Untracked | `ScopedPackets` |
| The 81 retirement candidates | 81 | See step 1 | `eventual.tsv` (layer-consistent if the candidates are kept) |
| `README.md` | 1 | Directory index | stays at the root |

Only `NoiseSurface` is named in `docs/codemap/owners.json`. The other 23 are claimed by the task statement. Add
them to owners.json, or confirm with formalrv-46.

## References that the move breaks or leaves stale

`refs_report.py` searched the tree for each moved module name and path (full `FormalRV/QParamSpecPPM/X.lean`,
dotted `FormalRV.QParamSpecPPM.X`, and the short `QParamSpecPPM/X.lean` form). It writes `refs_report.txt`
(examples per file) and `refs_report.json`.

| Category | Lines / files | Who fixes it |
|---|---|---|
| Lean `import` lines in tracked files under `FormalRV/` (409 lines inside this area), `FormalRV.lean` and `scripts/**/*.lean` | 977 lines / 530 files | `move.py`, automatically |
| Exact module or path strings in compiler, scripts or CI | 4 lines / 4 files | `move.py`, automatically. The files: `.github/workflows/lean_action_ci.yml:186` (`lake build … FormalRV.QParamSpecPPM.FromQppm`), `scripts/CheckSystemCorpus.ps1:21` (same target), `scripts/strip_name_prefixes.py:143` (path key of a one-shot patch script, `SourceSpecs`), `compiler/lib/progc.ml:5` (path in a comment, `SourceSpecs`) |
| Lean `import` lines in the **untracked** claimed files | 19 lines / 15 files: `Generic{Frame,RotationAllocation}`, `GenericQuarterSupport`, `NoiseSurface`, `PrimitiveRun{Allocation,Amplification,Backward,Certificate,Contraction,Frame,Region,Resources}`, `ScopedRun{Allocation,Intervals,Positions}` | **Hand edit, or extend `move.py`**. It lists Lean files with `git ls-files`, so it never sees these. Without this fix the claimed files stop compiling. |
| Exact names or paths outside `move.py`'s scope | 57 lines / 26 files (code-map files counted separately below) | Rewritable by exact string replacement in an extra pass. No build effect, only stale text: `docs/**` (design, maintenance, history), `FormalRV/**/*.md` and `*.json` (DesignReview_2026_09_04, GE2021 and CainXu reports, Examples/GE2021PreparationShared/README.md, Arithmetic/HANDOFF_SPECS.md), Lean comments that cite `QParamSpecPPM/X.lean` (Core/Symbolic/Tactics, Descent/CoherentPPM, Descent/Passes/{Rules,TraceNormSpec}, QParamPPM/{LadderConjugation,PauliAlgebra}, QParamSpec/Basis/ForgetBasis, QParamSpecQEC/Spec, scripts/{CheckQppmSpecs,CompileAllProgs,EmitQppmExamples}.lean), and `scripts/validation/legacy/validate_ppm_clifford_and_magic.py:9` (a docstring path followed by a backtick, which `move.py` skips) |
| Module name on the doc header line of moved files | 18 lines / 18 files | Optional, exact string |
| Brace globs over this directory in the code-map curation | `docs/codemap/areas.json` (component paths lines 622, 632, 642 and `entry_points`; 12 hits), `docs/codemap/findings.json` (31 hits) | **Hand edit.** These are patterns such as `FormalRV/QParamSpecPPM/{Spec,SpecParse,…}.lean`, not strings. After the move they match nothing, so `codemap.py area/where` loses the components. AGENTS.md now says new code goes in the subfolder that `codemap.py where` names, so each new folder needs its own `areas.json` entry. |
| Mentions of the directory alone | `README.md`, `AGENTS.md`, `FormalRV/{Descent,PPM,QParamPPM}/README.md`, `docs/maintenance/*`, `docs/design/PROG_TO_QPPM_PASSES.md` | Nothing breaks, because the directory still exists |
| `FormalRV.QParamSpecPPM.X.decl`, `open FormalRV.QParamSpecPPM.X`, `#verify_clean …` inside Lean | 2,102 occurrences | Nothing to do. These are namespaces, which do not change. This includes the declaration-name strings in `ProductionConditions.lean:18-20`, which stay correct. |

- **Run-time path construction:** none found. No script, OCaml file, CI step or Lean `SourceLoad`/`Programs*`
  reader builds a path into this directory. `scripts/codemap/*` hardcodes no path here.
- **Untracked importers outside the area:** none import a moved module.

## Risks

1. **Claimed files get edited.** `move.py` refuses to move claimed paths, but it still rewrites their import lines.
   This touches 25 claimed files outside the area (37 lines):
   - formalrv-46: 16 files in `Descent/Passes`, 2 in GE2021 `Semantic/Compilation`, and
     `Examples/Grover/ArtifactIsTheCompilation`
   - formalrv-0e: 2 in Gidney2025 `Semantic/Compilation`
   - formalrv-8e: 2 in CainXu2026 `Semantic/Compilation`

   Inside the area it would also rewrite the tracked, locally modified `FlushCertificate.lean` (2 lines). Apply
   only in a window the three owners agree to.
2. **The untracked claimed files would break.** `move.py` never rewrites their 19 import lines (see the
   references table), so formalrv-46's 15 files stop compiling unless they are edited by hand.
3. **The second wave depends on step 1.** If only the candidates are retired, 165 dead modules still move. Two
   whole folders, `RecordAdmission` and `CitedCalls`, would exist only to be deleted.
4. **One build slot.** The move rebuilds the cones of 530 importing files, and only one lake build may run at a
   time on the shared cache.
5. **Two folders are small.** `Source` has 3 files and `Pins` has 1. Each is kept because its subject is distinct:
   source-only statements, and pins.
6. **Index freshness.** The measurements use the index of 2026-10-04 09:02. AGENTS.md already forbids new flat
   files here, but anything added since must be re-run through `design.py` and `validate_mapping.py`.

## Files in this directory

| File | What it is |
|---|---|
| `common.py` | Shared loaders: tree file list (tracked + untracked, `archive/` and scratch excluded) and the Lean import parser |
| `refs.py` | Raw scan of every textual mention of the area → `refs.json`, `constructed.json` |
| `retire.py` | Step 1: importers, retirement candidates and second wave → `retire.json` |
| `depth.py` | Dependency depth of each module → `depth.txt` |
| `design.py` | Layer order, rules and overrides → `mapping.tsv`, `stays.tsv`, `eventual.tsv`, `layout.json` |
| `validate_mapping.py` | Checks `mapping.tsv` and `stays.tsv` against the real file list and emulates `move.py`'s refusals. Result: 0 unmatched, 0 duplicates, 0 uncovered, 0 existing targets, 0 claimed, 0 untracked. |
| `pairs_from_index.py` | Two-way pairs and acyclicity measured on the index `edges` table |
| `refs_report.py` | The reference inventory above → `refs_report.txt`, `refs_report.json` |
