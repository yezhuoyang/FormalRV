# Printed Shor compiler and inverse-QFT budget — 2026-09-18

Whole Shor remains open. This checkpoint does not prove the main saved `.qppm` file.
The artifact is unchanged. It closes the printed H/readout/QFT callees and supplies
generic saved-program quantum/outcome transport for retained-call certificates.

## Accepted result

`ShorPrintedQft.compiler_with_budget` proves execution of the inverse-QFT call using
the current compiler's printed gadget library. Its complete generated bounds are
`(phaseError n, 1, 1, 1)` and its error is at most the evaluated saved `synthEps` budget.
All generated layout, capture and physical conditions are discharged. Swap calls remain
in the target. The readout certificate has zero error and unit amplification.
H, readout and QFT are currently tested at fresh root entries; these are not whole-program
certificates attached after the multiplication prefix.

The six new framework modules are `CertifiedNormalizedRun`,
`CertifiedNormalizedBackward`, `CertifiedPrintedMeasurement`, `CertifiedPrintedFrontend`,
`CertifiedSavedFrontend` and `CertifiedSavedOutcomes`. They:

- normalize coherent leaves through existing allocation correctness;
- rebuild loop layouts from the actual printed body certificate;
- certify singleton-Z measurement/readout using the existing clean-ancilla rule;
- recursively check retained callee bodies without a whole-program inlining fallback;
- pin the saved syntax to `railNorm` of the actual compiler output;
- transport both quantum and outcome specs, retaining source and compiler error.

Do not assume measurement normalization is equal on arbitrary ancilla inputs. Do not reuse
the raw loop pitch for a printed body: `mWidth` is syntactic, and association changes it.

## Validation

Target: `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft`.
4,249 Lake jobs, zero errors; 56 selected exports accepted, none missing/rejected.
There are 40 new exports in 13 files (930 Lean lines). All lines are below 100 characters.
All 823 target inputs were recorded and match both checkout and isolated build sources.
No unresolved literal readers. Only the standard permitted axioms occur.

Evidence directory:
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-saved-closure-20260918-849/evidence/`.
See `ShorPrintedCompiler.validation.json`, `ReusableCompilation.source-check.json`,
`ReusableCompilation.sources.json`, `ReusableCompilation.build.log`, and `static-check.json`.
Manifest SHA256: `7999c16b6aa976ba8af18fa3d64b77e6cd69394c51af3f32a6d1cd38b3d83882`.
Build log SHA256: `ce474da38d8203769a81626db41abd419f83ea5cca303580d4c32b00122c8692`.
Final build peak worker memory: 3,459,678,208 bytes; no workers stopped.

## Scalability trap and fix

Combined generated-definition/conditions/execution files exceeded 8 GiB and were stopped.
Splitting these into imported modules and marking `generated` locally irreducible prevents
elaboration from repeatedly expanding the certificate. Kernel reductions still establish
the closed shape pins. Use `qppm_prepare_closed` for these generated conditions;
`qppm_discharge_conditions` expanded the combined readout case beyond the memory limit.
The definition-only QFT probe passed below 3 GB, distinguishing construction from later
elaboration expansion. Final split Lake build passed; probes alone are not the evidence.

## Remaining whole-program work

1. Complete shifted multiplier/in-place/MCP certificates and physical admission.
2. Extend the checked modular-adder unit bounds below through the multiplication/MCP prefix.
3. Certify its printed form and attach H/QFT/readout at the actual preceding exits.
4. Integrate the actual saved file and its complete parsed specification. The old main
   artifact differs from current compiler output; these tests use `printedRawGs`, not a
   false equality with the old file. A current candidate exists in the other task's scratch
   workspace. Preserve leading code/witness metadata when replacing any rendered artifact.
5. Derive both final columns from existing source specs using the checked compiler packet,
   discharge all premises, and validate the final saved-file obligation with fresh hashes.

No source algorithm was reproved; no commits were made. Shared handoff/ledger were not edited.

## Additional accepted checkpoint: shifted modular-adder unit bounds

`ShorShiftedModularComposition.unit_bounds` now proves that the actual shifted modular-adder
certificate has bounds `(0, 1, 1, 1)` for every environment. Operands, offset, site, record
entry and incoming classical map remain symbolic, with the existing binder freshness
premises. `preserves_suffix_bounds` proves that sequencing this certificate before a following
certificate preserves the following certificate's complete bounds. This does not erase an
approximate source specification's error; these are the compiler packet's quantitative bounds.

The proof uses the actual preparation, carry, adder, conditional-adder, subtraction,
comparison, controlled-comparison and final-copy certificates. It does not replace their
allocation state or merely use their `isExact` flags. These arithmetic certificates refer
to the resolved raw library; their printed assembly is still outstanding.

New modules: `CertifiedCompositionBounds`, `ShorShiftedPreparationUnit`,
`ShorShiftedAdditionUnit`, `ShorShiftedComparisonUnit`, `ShorShiftedModularUnit`, and aggregate
`ShorPrintedApproximationContracts`. The four generic projections keep sequence and exit
metadata separate from the large callee implementation.

Final aggregate validation:

- Target: `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedApproximationContracts`.
- 4,504 Lake jobs, zero errors; 75 selected exports, none missing or rejected.
- Cumulative new work in this handoff: 59 exports in 19 Lean files, 1,227 lines.
- 1,086 actual target inputs; 1,133 manifest inputs including 47 historical extras.
- Every input matches main and isolated sources; no unrecorded inputs or unresolved readers.
- All new Lean lines are below 100 characters; no prohibited proof shortcuts.
- Final build peak worker memory: 3,834,372,096 bytes; no workers stopped.

Evidence is in the same task root's `unit-evidence/` directory. Read
`ShorPrintedApproximation.validation.json`, `ReusableCompilation.source-check.json`,
`ReusableCompilation.sources.json`, `ReusableCompilation.build.log`, and `static-check.json`.
Manifest SHA256: `ae15e7ca1db95a637350382f0bb97e4d3636c0715a42df0ceefe523af196f4f0`.
Build log SHA256: `55a61e074ccdc1fa12673fc5ca56ba196858622e5ce6c892667faa63a17d2438`.

Attempts are retained. Arithmetic build 01 was stopped to reuse compatible dependency
caches; `cache-reuse.json` records the 11 reused modules. Lake checked their dependency hashes.
Build 02 failed only preparation-bound proof argument inference; supply the hygiene and
freshness proofs explicitly. Builds 03/04 failed comparison-bound rewriting: marking its
record aliases locally irreducible hid definitional equalities needed by the dependent
sequence types. Keep comparison's aliases transparent and its callee implementations opaque;
rewrite sequence bounds before simplifying child bounds. The modular parent's explicitly
typed child interfaces do support opaque record aliases and retain that protection.
Build 05 is the complete successful aggregate. No own builds remain running.

Whole Shor and the final saved-file obligation remain open. The artifact and ledger are
unchanged. Continue with the multiplier/MCP and actual printed whole-program composition;
do not count these callee and budget results as a whole-program theorem.

## Accepted checkpoint: full in-place multiplication unit bounds

`ShorShiftedInPlace.unit_bounds` proves that the actual retained in-place multiplier has
the complete bounds `(0, 1, 1, 1)`. Its forward multiplication, controlled accumulator swap,
and inverse multiplication use their actual shifted allocation entries and exits.
`preserves_suffix_bounds` proves equality with a following certificate's complete bounds.
Zero added error alone would not establish this: all amplification factors are proved too.

The multiplier loop theorem is general in its value and modulus expressions, offset, site,
record entry and incoming classical map, with the existing binder hygiene premises.
The two call-level directions and the in-place call currently use the published canonical
argument syntax. Caller-specific argument adapters and MCP assembly still need their own
typed applications. These arithmetic certificates use the resolved raw library; this is
not a normalization theorem for the printed arithmetic library.

New work: 12 clean exports in five files, 249 Lean lines:

- `ShorShiftedMultiplierUnit`: actual loop, forward/inverse calls, suffix bounds.
- `ShorShiftedSwapUnit`: controlled-swap leaf, loop and enclosing call unit bounds.
- `ShorShiftedInPlaceUnit`: complete body, retained call and suffix bounds.
- `QParamSpecPPM/CertifiedSavedFuel`: raise source/target recursion limits while preserving
  the saved artifact, conditions, allocation metadata and full error bounds.
- `ShorMultiplicationApproximationContracts`: aggregate, including the published physical
  admission contracts and the earlier printed-QFT approximation checkpoint.

The multiplier/in-place dependency proofs were reused from the other task's published work;
they are not counted as these 12 new exports. The source algorithm was not reproved.

### Validation

Target: `FormalRV.Audit.CompilationApproximation_2026_09_05.
ShorMultiplicationApproximationContracts` (one module name, without the displayed newline).

- 4,570 Lake jobs, exit zero; 214 selected exports from 76 modules, none missing or rejected.
- 1,152 actual target inputs; 1,199 manifest inputs including 47 historical extras.
- Every recorded input matches main and isolated sources; no unrecorded inputs, unresolved
  literal readers, or source mismatches. Final verification: 2026-09-18T21:30:17Z.
- New Lean lines are below 100 characters; no prohibited proof shortcuts.
- Final build peak worker memory: 3,288,399,872 bytes; no workers stopped by the memory limit.

Evidence: the same task root's `multiplier-evidence/` directory. Read
`ShorMultiplicationApproximation.validation.json`, `ReusableCompilation.source-check.json`,
`ReusableCompilation.sources.json`, `ReusableCompilation.build.log`, and `static-check.json`.
The validator's historical field name `new_exports` means selected exports here: only 12
of the 214 belong to the five new approximation files listed above.

Manifest SHA256: `ce76ec306f1ecc5f4bf2547301c32b4d19ea8ef8a416de30d8bcb5911e1d7680`.
Build log SHA256: `7da7a581023c2eedcc97ccf4a12822b0d99063b2f79a893941cc71a153052ccc`.

### Proof and build lessons

For these dependent loop projections, supply `ctx`, `sf` and `tf` explicitly to
`CertifiedPacket.deriveLoop_bounds`. Inferring the context through `count.records` left a
metavariable and rejected both initial loop proofs. The statement and hypotheses were
unchanged. The corrected multiplier direct check accepted all three exports; the final
Lake build accepted both corrected loop files and their enclosing in-place theorem.

Build history is retained: `multiplier-dependencies-01` passed 4,494 jobs. Aggregate attempt
01 was stopped during prolonged startup, before any proof worker was recorded. Attempt 02
used verbose logging and `--no-cache`, encountered the earlier swap-proof inference failure,
and was stopped before refreshing the corrected sources. Attempt 03 is the successful full
aggregate. Compatible cache reuse is recorded separately for the two attempts; all reused
sources were byte-identical, and Lake checked their dependency hashes.

Lean LSP diagnostics on the main-checkout file automatically launched a separate
`lake setup-file` dependency build. That redundant owned process tree was stopped; its
partial diagnostics are not validation evidence. Avoid triggering an additional main build
while using the isolated workspace. All accepted evidence above comes from the isolated,
two-thread, memory-limited CLI build. No owned proof builds remain running.

### Next work

1. Apply the general multiplier-loop bound to caller-specific multiplier expressions and
   the MCP construction as those raw contracts are published. A draft
   `ShorActualMultiplicationUnit.lean` is in this task's scratch root, **unvalidated** and
   not imported or counted in this checkpoint. Check current adapter signatures before use.
2. Close the MCP and whole-program quantitative composition using unit prefix/suffix rules.
3. Certify the printed arithmetic library and attach H/QFT/readout at actual preceding exits.
4. Integrate the current saved artifact, preserving its leading metadata, and derive both
   final parsed columns from the source specs with the actual synthesis error retained.

The `.qppm` artifact and whole-program coverage ledger are unchanged. The final whole-Shor
saved-file theorem still does not exist. Shared handoff/ledger were not edited; no commits.

## Printed QFT/readout suffix validated (2026-09-18, 22:30 UTC)

The actual final two Shor statements now compose against the printed gadget library,
with the readout starting at the QFT's actual allocation exit. The generated certificate
retains both calls, has complete bound `(phaseError m, 1, 1, 1)`, and its execution theorem
bounds the compiler error by the declared synthesis budget. Parameter environments are
arbitrary. This certifies the two-statement suffix from a fresh entry. It does **not** attach
the QFT after multiplication and is **not** the whole saved-file Shor theorem.

### New checked code

- `QParamSpecPPM/CertifiedReadoutLoop` and `CertifiedReadoutLoopRules`: reusable corrected
  measurement loops, with arbitrary caller entry, explicit conditions/intervals/exits, and
  complete unit bounds.
- `ShorPrintedReadoutAt` and `ShorPrintedReadoutAdmission`: the exact final call arguments
  `m, 0, rec, rec+m`, discharged physical conditions, and an adapter after an existing
  certificate. Appending the readout preserves all four bounds of that certificate.
- `ShorPrintedActualQft` and `ShorPrintedActualQftOutputs`: actual `qftInv(m, 0)`, arbitrary
  parameter environment, complete error bound and checked allocator outputs.
- `ShorPrintedTailBuild`, `ShorPrintedTailConditions`, `ShorPrintedTail`, and
  `ShorPrintedTailContracts`: actual printed composition, discharged scalar separation,
  execution and synthesis-budget theorem, and aggregate.

There are 32 new clean exports in these ten files, 568 Lean lines, all below 100 characters.
No algorithm was reproved; no proof shortcuts or target-semantics assumptions were added.

### Aggregate evidence

Target `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailContracts`:

- **4,581 jobs, exit 0**; 246 selected exports from 86 modules, none missing or rejected.
- 1,163 actual target inputs; 1,210 manifest inputs including historical extras.
- No source mismatches, unrecorded target inputs, or unresolved literal readers.
- Final source check at 2026-09-18T22:30:34Z; validator at 22:30:46Z.
- Peak worker memory 3,604,332,544 bytes; no memory-limit stops.
- Snapshot used `--target` before the build; two Lean threads and `-M8000` remained in force.

Evidence is in this task root's `tail-evidence/`: `ShorPrintedTail.validation.json`,
`ReusableCompilation.source-check.json`, `ReusableCompilation.sources.json`,
`ReusableCompilation.build.log`, its memory report, and `static-check.json`.
The validator now distinguishes **selected** exports from the 32 genuinely new exports.

Manifest SHA256: `2d1acfaee3ae3416e324e9b0f8cd78f65e2a60b86b4c5512fc0dcfa1d0924836`.
Build-log SHA256: `67ad62dae4677f380080f61af52488b2d14139cf0cfaf30137d48a374b406d04`.

### Repair lessons and remaining scope

Dependent `Generated` values contain their target in their type. Rewriting that target
inside a certificate can produce an ill-typed motive; the tail resolution uses a direct
`congrArg` equality instead. Qualify `QParamPPMAST.app` inside an unconstrained `some` or
lambda. Freshness propositions use `apply of_decide_eq_true; qppm_kernel_rfl`, because
`qppm_kernel_rfl` expects an equality. Avoid `prefix` as a Lean identifier. Failed direct
attempts and their backups are retained and are not accepted evidence.

The readout's arbitrary-entry problem is closed. QFT after the real prefix, the printed
arithmetic library, whole-program assembly, and final parsed-column transport remain.
The saved `.qppm` and whole-program ledger remain unchanged; whole Shor is still OPEN, 8/10.

The independent follow-on check described below has completed. It is outside the repository
and is not part of the 32-export checkpoint. `QftAtProbe.lean` remains an unrun scratch
experiment, not an accepted theorem or an intended public API.

## Actual arithmetic statement: complete unit bounds checked locally

At 2026-09-18T22:46:33Z, all **19 new exports** in five quantitative files passed their
complete direct checks, with only standard axioms. These extend the unit-bound chain through
the actual caller expressions, the entire MCP wrapper, and the outer `j` loop. The source
is Shor's real modular-multiplication statement; no algorithm proof was repeated.

The endpoint is `ShorCellLoop.unit_bounds`: the actual retained-call certificate has complete
bound `(0, 1, 1, 1)` at arbitrary capture-free allocation entries. Its companion
`preserves_suffix_bounds` proves that a following certificate retains its complete bound.
This is stronger than the zero-error flag: amplification is proved separately.

### Files and exact scope

The files are in this task root's **`actual-approx-check/`**:

- `ShorActualMultiplicationUnit.lean`: caller-supplied multiplier expressions, in-place body
  and call, and preservation of a following bound; four exports.
- `ShorMCPEncodeUnit.lean`: actual encoding leaf, loop, reverse call and adapter; four exports.
- `ShorMCPUnit.lean`: emitted before/after copies, actual MCP body/call, and reusable bounds
  projections for embedding and source/target reassociation; six exports.
- `ShorCellUnit.lean`: arbitrary emitted copy base, full actual outer cell, and target-equality
  transport of bounds; three exports.
- `ShorCellLoopUnit.lean`: the actual second top-level statement and preservation of its
  following certificate's full budget; two exports. Source/target fuels are 52/160.

There are 337 new Lean lines, all below 100 characters, and no prohibited proof shortcuts.
These proofs reuse the other task's checked raw certificates. **They are not printed-library
certificates, are not yet published in main, and do not establish the whole `.qppm` theorem.**
The existing top-level draft `ShorActualMultiplicationUnit.lean` outside this subdirectory
still has the future qualified import; the checked version is inside `actual-approx-check/`.

### Evidence and reuse

- `ActualLoopApproximation.validation.json`: success, 19 new exports and 18 independently
  rechecked dependency exports, no failures or source drift.
- `ActualMCPApproximation.validation.json`: earlier 14-export MCP checkpoint.
- `sources.json`, `mcp-sources.json`, `cell-sources.json`: frozen source hashes, ending at
  42 dependency modules.
- `mcp-cache-provenance.json` and `cell-cache-provenance.json`: 36 reused completed checked
  artifacts, their hashes, source hashes, and successful build logs. Cache reuse was limited
  to exit-zero, non-rejected checks newer than the unchanged source. This is local reuse,
  **not** a substitute for a repository snapshot/aggregate on publication.
- The six initial dependencies were rechecked from source in the isolated workspace. Their
  direct logs end in `independent-02`; the first attempt failed before Lean checking because
  the external source needed `--root`. All five new files have completed exit-zero checks.
- Peak new direct worker memory: 3,284,971,520 bytes; no memory stops. One harmless unused-simp
  warning remains in `ShorCellLoopUnit`; there are no proof errors or rejected guards.
- The published suffix's 1,210 manifest inputs were reverified at 22:46:34Z with no mismatches.
  No owned proof build remains running.

### Integration still required

The raw-certificate task owns the adapters' main-repository publication. Once those modules
are published, qualify the short imports in these five files and run the target-snapshot
aggregate before counting them as a repository milestone. The three generic bounds
projections can live beside the corresponding `QParamSpecPPM` constructors on integration.

For whole Shor, certify the **printed** arithmetic library, attach the inverse QFT at the
real preceding exits, and then join the final target-only spec/proof. The existing printed
frontend may build that tail from the actual cached prefix; a fresh-entry suffix theorem
alone is insufficient. Reuse the checked readout adapter and both source-spec transfer
interfaces, preserving source error as well as the compiler budget. No final `.qppm`
obligation has been written or claimed by this checkpoint. Saved artifact and ledger stay
unchanged; whole Shor remains **OPEN, 8/10**.
