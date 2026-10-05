# Registered corpus and LP2 service boundary — 2026-09-18

Overall engineering estimate remains **95%**, with the previous ±15 percentage-point
uncertainty. No claim of full compiler verification or a passing complete release gate.

## Explicit release inventory

`Examples/CORPUS_MANIFEST.tsv` registers all 51 QPPM sources before any writes occur.
It distinguishes required positives, accepted historical controls, and typed refusals with
required diagnostic prefixes. Control artifacts are never regenerated. Missing, additional,
duplicate, misclassified or wrongly refused inputs fail; names containing `Bad` give no waiver.

The stages are ordinary system lowering (27), a specialized system exporter (3), or QEC-only.
Both system stages enter the final system round-trip inventory. QEC-only inputs do not need
invented machine contracts. Raw and census-bearing QEC formats are recorded explicitly.
This is test-inventory admission, not a Lean compiler-correctness theorem.

The current QEC scan gives:

- 34 compiled positive sources, all byte-fresh;
- two failed required positives: `Lookup/Lookup` and `Lookup/LookupLegacy`, still refused for
  captured global register capacity;
- 15 preserved controls: seven compile, eight give their required typed refusal.

Seventeen QEC files were regenerated. Every one of the 273 changed lines updates a gadget's
`LogicData` capacity header to the previously repaired global data-family width. No instruction
body changed. Hash comparisons preserve all 22 existing control source/target files.
This corrects stale artifacts and the release harness's implicit filename assumptions.

The production `lower --manifest` command uses the same admitted stage inventory. It reports
each source before lowering, so a slow example cannot hide all earlier results in buffered output.
The full native suite passes. The focused corpus controls also pass after the final driver change.
They cover exact inventory, typed refusal reasons, false acceptance, positive `Bad` filenames,
raw output, artifact preservation and real public-driver stage selection.
The final loader also rejects a raw-format ordinary-system entry: that stage's public emitter
always appends the census, so accepting contradictory metadata would make freshness impossible.
The two small system examples `AutomaticRenaming/nested` and `ContractInputs/parallel_frames`
were also regenerated and checked unchanged. Their only addition is the generated entry-point
comment; their authored contracts and executable bodies are preserved.

## Actual LP2/CCZ system resource certificate

`Examples/ResourceComposition/MultiLogical.qppm` requests one CCZ with three data logicals.
The independently certified QEC artifact uses an LP2 code with `n = 6`, `k = 2`: two packed data
blocks (12 physical qubits) and three full encoded output blocks (18).

The new illustrative `.machine` and `.sysspec` supply a factory with five private qubits,
5000 ns delivery latency and nonzero gate, decoder, classical and routing reservations.
The native compiler emits `MultiLogical.sysprog`; its QEC output remains byte-identical.
`Examples/ResourceComposition/System.lean` reads that actual system file through the existing
strict resource certificate command, without introducing another counter or resource semantics.

The kernel checks:

- the exact QEC CCZ request, packed data width and full physical output port;
- system peak = certified QEC reservation + 5 = **35 qubits**;
- completion = **6000 ns**, including initial preparation;
- work on gates, factories, decoders, classical bandwidth, routing bandwidth and ancilla
  preparation respectively: **[5000, 5000, 5000, 5000, 5000, 23000]** in the existing service units;
- every service fits its declared supply at every natural-number time;
- both a 30-qubit machine and deletion of factory workspace are rejected.

The factory implementation's physical adequacy is assumed. This example requests a prepared
state; it does not consume it in an injection, or require idle-data extraction during a data
operation. Existing extraction/injection proofs remain separate. The result closes the
selected LP2/CCZ profile's accounting connection, not all service profiles or all QPPM programs.

## Evidence and remaining release work

Local logs are under `compiler/_scratch/`:

- `corpus-manifest-native-suite.log`: complete native suite, exit 0;
- `corpus-manifest-final-controls.log`: final manifest/driver controls, exit 0;
- `registered-corpus-final.log`: exit 1, solely the two required Lookup refusals;
- `multilogical-system-proof.log`: complete actual-file certificate and nine clean exported checks;
- `multilogical-system-build.log`: normal Lean dependency build, exit 0 (4213 jobs);
- `multilogical-system-freshness.log`: manifest-selected public lowering check, both artifacts
  unchanged, exit 0;
- `registered-system-profile.log`: incomplete ordinary-system scan, interrupted on Cuccaro;
- `registered-system-cutoff.json`: recorded CPU/memory and stopping points of the two broad audits.

The first system scan spent over ten CPU minutes on Cuccaro without completing it. It was
restarted with existing compiler profiling enabled. Nested release-bound computation is a
measured bottleneck: `ccMAJ` release alone allocated about 655 million words and used 54 CPU
seconds. A later Cuccaro release scope used 223 CPU seconds and allocated about 3.28 billion
words. The profiled scan was stopped after more than 11 CPU minutes; no complete Cuccaro system
artifact had been produced. The separate 30-file Lean round-trip attempt was stopped after
more than seven CPU minutes without a completed verdict. These are incomplete audits, not passes
or demonstrated parser errors. The saved system inventory is 658,823,543 bytes: the two Grover
files alone are about 185 MB and 270 MB. Expression growth and repeated completion calculation
must be addressed before repeating this whole matrix. The next action is a targeted native
timing/summary refactor and unchanged resource checks, not additional quantum semantics proofs.
This scan has not supplied a passing whole-system freshness or certificate result.
Later failures must not be inferred absent because an earlier input is slow or refused.

The three general exit obligations remain: generic symbolic native-plan composition, the
remaining selected-service/counter connections, and the complete release matrix. No new
fault-tolerance, geometry or QPPM semantic milestone is added.

## Exact local clocks and release completion follow-up

R2 now builds local loop/surgery/batched-magic durations without subtracting the accumulated
caller clock. Scope completion factors that inherited clock when a direct operation or call
provides an anchor; empty callees retain their declared return horizon. Unsupported
decompositions and binder capture use the existing conservative completion calculation.
An exact zero-or-one guarded-maximum rule prevents repeated serial conditional clocks from
duplicating their entire prefix. The native checker reuses the loop-allocation Boolean bound.

`QParamSpecSys/ClockResidual.lean` proves decomposition and the guarded-maximum rule for all
scalar/table environments. `LocalGadgetScaling/ClockOutputs.lean` kernel-checks 169 actual
native results, including refusals, and derives their evaluation equalities. All six exported
checks pass `#verify_clean`. The normal dependency build passes. The release script regenerates
and checks the fixture's freshness before reusing it.

Final focused integration passes local-clock controls, resource lifetimes, surgery semantics,
guard reservation, all six scheduled extraction cases, the decoder's exported record frame,
and symbolic resource contracts. The complete native suite passes on the final version,
including the guarded-maximum and shared-expression equality changes
(`clock-final-native-suite.log`, exit 0).
The complete QEC scan still has 34 byte-fresh positives and the same two Lookup refusals;
all 22 historical control files retain their hashes. The latest native compiler reproduces
both LP2/CCZ artifacts byte-for-byte, preserving the existing 35-qubit/6000-ns certificate.

Logs: `guard-clock-lean.log`, `guard-clock-integration.log`,
`guard-clock-integration-tail.log`, `release-clock-native-suite.log`,
`clock-qec-freshness.log`, and `guard-clock-resource-freshness.log` in `compiler/_scratch/`.
The first measured Cuccaro release scope falls from about 54 to 10 CPU seconds. The later
`ccCtrlModAddConst` release completes in 208 CPU seconds (previously 223). The final public
clock run reaches all driver checks, then spends over 300 CPU seconds in rendering without
writing the system artifact. `cuccaro-uncached-render-cutoff.json` records that interrupted
probe. An isolated captured scope completes with precomputed call spans, but that timing is
not the public pipeline timing and is not used as a release-gate result.

The measured rendering issue prompted a separate refactor: reuse shared-expression
normalization for one render, and memoize name discovery by expression identity **and lexical
scope**. A cache hit in a gadget/loop cannot hide a free name at a later use outside that scope.
The single renderer implementation is checked in both cache contexts on 484 cases. A compact
35-level DAG with over 68 billion represented nodes prints the expected single multiplied
term. Overflow and nested cache-scope restoration controls pass. The complete final native
suite passes (`shared-render-native-suite.log`, exit 0), as do the six extraction cases and
lifetime checks. The actual LP2/CCZ QEC and system files remain byte-identical
(`shared-render-resource-freshness.log`). The public large-file retry is recorded separately
in `cuccaro-shared-render.log`. That run has now completed (exit 0): rendering took
610.797 CPU seconds and produced 396,901,271 bytes. The driver's witness diagnostics still
report bounds/precondition limitations; file production is not a resource certificate.

An opt-in `FORMALRV_PROFILE_SYS_SNAPSHOT` alongside `FORMALRV_PROFILE=1` preserves the actual
fully lowered AST before driver checks/rendering. It is local diagnostic runtime data, not
an admitted compiler input or certificate. It avoids repeating expensive lowering to inspect
later phases. No general exit obligation is relabeled complete from these local results.

The saved real AST exposed structural-equality work in the folding cache: one 63,029-node
timestamp required about 1.8 CPU seconds merely to fold. Rendering now owns a physical-node
fold cache and reuses normalization summaries across the whole render. Lowering retains its
previous cache policy. Both caches preserve exactly the existing arithmetic and release their
strong references on success or failure. No positivity/extra algebra rewrite was retained.

Replaying that complete Cuccaro AST takes **119.281 CPU seconds**, versus 610.797 in the
public run (about **5.1 times faster**). The intermediate physical-cache-only replay took
217.422 seconds. All three files have the same 396,901,271 bytes and SHA-256
`89bd0dd3fa7bc523a75cecb591695dd288ebea7fe102e5b6c685f79c3f4a45c4`.
The replay excludes lowering and driver checks; this is a renderer measurement, not a
whole-compiler speedup. The unusually large output remains a release concern.

Focused checks pass: 484 byte comparisons, 121 persistent-normalizer comparisons, shared-DAG
scaling, lexical-scope controls, overflow refusal and nested cache restoration. The final
public emitter reproduces both LP2/CCZ files byte-for-byte. The final full native rerun passes
(`persistent-render-native-suite.log`, exit 0).

The large Cuccaro Lean text round-trip **fails** at the configured `-M8000` limit. The
interpreter reports excessive memory consumption; the Windows process exits with
`-1073740791`. It is not an accepted artifact (`cuccaro-large-roundtrip.log`). The last
observed process snapshot exceeded 980 CPU seconds and 7.6 GiB resident memory. Increasing
the renderer's speed therefore does not close the large-file release gate. The emitted
text repeats a compact shared AST's large timestamp expressions; representation/reader
scalability remains an explicit release obligation.

The [system table-reader fix](SYSTEM_TABLE_READER_CHECKPOINT.md) separately repairs nested
commas/brackets and lost gadget capacities. Its new actual Table artifact passes, with
three kernel-checked preservation results. All **15 of the 30 registered saved system
files at most 250,000 bytes** also pass the repaired reader's round-trip check
(`registered-small-reader.log`, exit 0). The exact selection and the 15 larger outstanding
files are recorded in `registered-reader-selection.json`. These saved-file syntax checks
do not assert freshness, resource certification, or coverage of the other 15 files.

## Bounded gadget round-trip checking — 2026-09-18

The fresh Cuccaro output contains a 128 MB gadget and individual lines over 6 MB.
Its complete shared native AST is only about 1 MB. A tested positivity simplification
removed less than 5% of a representative timestamp and was not added to production.

`QParamSys.FromSys.RoundTrip.checkText` now owns the previous exact text and structural
check. Large files use `checkChunks`: check one complete gadget with the ordinary parser
and printer, then retain only its original declaration line for later chunks. Earlier
gadget bodies become `skip` only after their complete original bodies pass. The parser
consults earlier declarations only for name and arity; original spans and capacities are
also retained. Self-calls remain admitted and forward calls remain refused. The whole
remaining program is checked together, so late declarations cannot be hoisted past it.
Exhausting the chunk budget is an error. The same source loader handles imports first.

Every significant source line is checked. Exact text equality, scoped structure events,
operation/call fields, parameters and witnesses remain required. The structural check now
also explicitly compares program and gadget capacities. This command stores no theorem
or parsed program; `sys_def` and resource certification retain their existing roles.

The 29 positive/boundary/corruption controls and their CRLF variants pass. Both checking
methods give identical verdicts and statistics on all 15 selected small registered files.
The ordinary parser regression and actual Table reader/certificate also pass in a normal
Lean build (2015 jobs). The new controls are registered in the root and review script.
Logs: `chunk-reader-registered-controls.log`, `chunk-reader-corpus.log`, and
`chunk-reader-regression.log` under `compiler/_scratch/`, all exit 0.

All ten additional saved files from 0.85 MB to 12.9 MB pass the gadget-chunk check
(`registered-medium-reader.log`, exit 0). Together with the fifteen smaller files, this is
**25/30 registered saved system files**. This includes the saved Lookup artifacts; it does
not change the refusal of their original source inputs or establish freshness.

The next refactor removes duplicate work using a checked property of the actual parser.
`Parser.parseFile_same_lines` proves that equal significant lines produce exactly the same
program, including complete gadget bodies, lexical structure, arguments, timestamps and
capacities. Comment-based machine metadata remains on its separate resource-checking rail.
The reader now shares its CRLF-normalized significant-line projection with the checker.
`RoundTrip.certifyText` returns the original parsed file and proofs of parsing and exact
text equality. `TextCertificate.reparse` derives the structural reparse equality. Production
checking therefore needs only one parse and one print; it no longer constructs a second
large tree or repeatedly compares its expression fields.

All three new clean-axiom gates pass. The regression oracle still performs an actual second
parse on the 29 controls. The existing parser tests, Table certificate and fifteen small
real-file comparisons pass again with the proved one-parse path. Logs:
`proved-reader-build.log` (2015 successful jobs) and `proved-reader-corpus.log`, exit 0.

The fresh Cuccaro two-parse chunk retry **passes**, exit 0 in
`cuccaro-chunk-roundtrip.log`: 13,151 significant lines and 7,589 instructions in 25 gadgets.
It checks the same 396,901,271-byte output and SHA-256 recorded above at the unchanged
`-M8000 --tstack=131072` limits. This run started before the one-parse optimization and
therefore validates the earlier, more expensive chunk checker. It closes the observed
whole-file reader-memory failure. The registered smaller Cuccaro file was not replaced;
freshness and physical resource certification remain separate obligations.

The remaining five large saved files **all pass** the one-parse path, exit 0 in
`registered-large-reader.log`: Shor/ShorLegacy, Shor/Shor, Shor/Shor_LP2,
Grover/Grover and Grover/GroverLegacy, from 29 MB through 270 MB. The exact source paths
and byte sizes are in `registered-large-selection.json`. Registered saved-file reader
coverage is therefore **30/30**. The fresh 397 MB Cuccaro check is additional evidence,
not a replacement for a registered artifact or a source/resource certificate.

`scripts/drivers/ReviewSystemReaders.ps1` exposes this manifest-backed pass independently of
regeneration and the full native suite. It supports an explicit source selection or an
inventory-only run, checks missing/unknown files, and records each file's SHA-256, verdict
and log under a unique run directory in `compiler/_scratch/system-reader-review/`. Each
run has its own `results.json` and Lean inputs, preventing concurrent checks from overwriting
one another's inputs or misattributing a verdict. Small files share one
Lean invocation; large files run separately so their memory is released and completed
results are retained. The full review calls the same script. The hashes describe saved
files during this syntax check; they do not claim source regeneration or resource validity.
The final batched command passes Pauli/Pauli, ResourceComposition/MultiLogical and
ContractedExtraction/Addressed (`system-reader-batched-command.log`, exit 0), recording all
three successful checks and unchanged hashes. Inventory-only selection finds exactly 30
registered files; an unknown source is refused. Both PowerShell scripts pass syntax checks.
The final run-directory isolation also passes an actual Pauli reader check
(`system-reader-isolated-command.log`, exit 0); its report and Lean input reside in that
run's unique directory.

Run the complete saved-file pass from the repository root:

```powershell
./scripts/drivers/ReviewSystemReaders.ps1
```

Use `-InventoryOnly` to list its exact scope, or `-Source 'Pauli/Pauli.qppm'` for a
focused rerun. This command builds the current reader before reading the external files;
it does not rely on cached example modules.

The original LP2/CCZ resource rebuild was intentionally interrupted before completion:
inspection found that numerical recurrence admission imported full operand/recursive-history
proofs solely for scalar agreement. Its partial log is not a passed certificate.

`ScalarEnvironmentAgreement.lean` now owns that shared scalar foundation. The existing
`OperandEnvironmentAgreement.Free`, `Agrees`, `Agrees.index` and `Agrees.prepend` names and
statements are preserved. `NestedCallFrame.eval_agree` delegates to the same foundational
lemma. `RecursiveResourceCheck` imports the scalar foundation and its actual normalization
and calling-convention dependencies, without importing the entire operand-history module.
The import audit identifies 114 old modules removed from this resource path; no check,
resource equation or semantic theorem is deleted. The replacement normal build **passes**:
`scalar-core-resource-build.log`, exit 0, 4,101 jobs rather than 4,214. The scalar foundation's
three clean-axiom gates, numerical recurrence checks, all native-plan checks, actual QEC
artifact certificates and uniform Table resource certificate pass on the smaller path.

The actual LP2/CCZ system certificate also passes all nine clean-axiom gates: **35 physical
qubits**, **6000 ns**, and service work **[5000, 5000, 5000, 5000, 5000, 23000]**, under the
same declared factory assumptions. Its missing-workspace and insufficient-physical-supply
controls remain rejected. This validates the new parser and smaller dependency path against
the same complete selected resource result; it does not close generic symbolic composition
or the other source/service connections.

A direct old-module compatibility check initially encountered an uncached dependency,
`ScopedConditionAdmission`; this was not a theorem counterexample. The separate normal
`OperandEnvironmentAgreement` compatibility build then **passes**, exit 0 in
`scalar-core-compat-build.log` (4,050 jobs), including the preserved `NestedCallFrame`
interface and all operand, selector, preparation and context-agreement clean-axiom checks.
Both final builds are complete; no full root build, fresh full-system regeneration, generic
parameter-plan admission or complete release certification is claimed by this batch.
