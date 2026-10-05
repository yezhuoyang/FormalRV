# Success-proof handoff — 2026-09-05 source repair

Repository/Lake root: `C:/Users/yezhu/Documents/FormalRV`.
The app workspace is its nested `FormalRV` source directory.

## Current repair status

Read `RepairPass.md` first. The actual shared GE2021 source now requires modular
tables, their ANF phase corrections, adequate coset capacity, distinct prime factors,
safe copy extents, a quantified padding budget, and a single-piece layout compatible
with the existing preparation. The GE outcome target is now 1/16: half of the ideal
model's 1/8 lower bound is reserved for arithmetic approximation.
There is also a sufficient large-order guard: no positive power of g below
`2^nA+ehD*(2^ehL-1)` is one modulo N. The new formal noncollision lemmas derive
injectivity on the actual signed exponent support from this parsed arithmetic condition.

The final nonemptiness fixture must be N=437=19*23, g=2, gInv=219, ehD=42,
ehM=6, ehL=1, nA=7, numMults=8, bits=gSep=pieceLen=28, cm=19, W=9,
wExp=wMul=1, numWinMul=28, Ninv=262907037. Its 16 scalar table factors are
in `ge2021-tables-N437.json`. The previous N=15 fixtures do not meet the new order
guard; do not describe them as inhabitants of the final contract.
The quantum body is preserved. General runway encoding and the positive success
bound remain unfinished; no author defect has been established.

`ZeroTableCounterexample.lean` has been renamed `ZeroTableRegression.lean`. Its
headline `parsed_rejected_execution` records that the old zero-table execution is
now rejected by the parsed requires. The former theorem asserting that it was admitted
is deliberately removed. The old validation manifest below describes the old source.

New proof owners: `Basis/EncodingValidity.lean`,
`Shor/EkeraHastad/FactoringReduction.lean`, GE `TableContractRegression.lean`,
`Basis/CosetAdditionValidity.lean`, `Shor/EkeraHastad/ArithmeticBudget.lean`, and
GE `PaddingRegression.lean`. All now pass the ordinary `Audit.Hoare` aggregate.
The table regression proves every actual parsed requires clause at N437, including
both arrays, and independently rejects zero T and a corrupted Tbar bit.

Final source refresh: PASS, 3,982 jobs. Final ordinary integration with the table
regression imported: PASS, 3,983 jobs. All 690 recorded integration inputs, including
637 local Lean modules, stayed unchanged. `RepairValidation.json` records failures
as well as successes; read `RepairPass.md` for the exact scope.

**Current PPM artifact boundary:** the final maintained Lean emitter refused
`powerProduct`, `powerProductRelease`, and `gIdealIQFTRead` because temporary-site
footprints depend on an outer loop index. Do not bypass `loopLayoutOK`, return to
empty-environment pitch evaluation, or patch only inherited metadata. The existing
GE2021 `.qppm` is stale and still carries the old 1/8 target. The OCaml comparison
reports two matching outputs and one different (GE), despite returning exit code zero.
See `CompilerBoundaryRepair.md` before attempting further propagation.

For future source edits, refresh readers with
`python scripts/build/build_hoare.py --source-directory FormalRV/Audit/GidneyEkera2021`.
The filter follows `use` includes and conservatively refreshes unknown paths; it now
recognizes unrelated `.spec` readers and selects 21 GE-related binding modules.
The default still refreshes all source bindings. Serialize ordinary builds and add
new imports before starting a build, not while Lake's dependency graph is in use.

## Historical result before this repair

The pre-repair GE2021 success contract was false. The complete theorem
`FormalRV.Audit.GidneyEkera2021.ZeroTableCounterexample.parsed_counterexample`
now passes the ordinary Lean build and its transitive clean-proof gate. It joins:

1. Every actual parsed requires clause at N=15, factors 3 and 5, and T=Tbar=0.
2. The exact parsed all-zero preparation and a trace-one input.
3. The actual draft gadget environment and complete program lowering at fuel 64.
4. Accepted-event probability exactly zero after executing that program.
5. Failure of the actual parsed outcome column, which requires at least 1/8.

The canonical source and requested draft have equal bodies and top-level specs.
This is a defect in the present `.prog` claim, not a refutation of published Shor or
Ekerå–Håstad algorithms. A positive bound cannot be proved from these preconditions.
Do not replace this finding with a theorem assuming the desired output distribution.

## Proof owners; all listed components have passed ordinary builds

- `Shor/EkeraHastad/NonzeroSuccess.lean`: analytic integer-label nonzero-event sum
  at least 1/8, under explicit m/ell/d conditions. Not a circuit-distribution theorem.
- `Shor/EkeraHastad/SourceEvent.lean` and `Audit/SuccessEventBindings.lean`: actual
  SExpr/SProp evaluation, centered-residue expression, and paper/draft event pins.
- `QParamSpec/Basis/IQFTUniform.lean` and GE `HoareIQFTUniform.lean`: existing
  inverse-QFT action and source-bound Hoare loop for arbitrary supported matrices.
- GE `HoareSegCoh.lean`: actual segmented QROM, coherent pairs, density support,
  source lowering/existence, and distinct caller/binder environments.
- GE `HoareCopyWindow.lean`: actual width-one copy cancellation and covariance.
- GE `ZeroTableProgram.lean`: all 18 gates for the actual loaded source cell and
  four independent uniform records; no replacement evaluator or gadget oracle.
- GE `ZeroTableWitness.lean`: three gates certifying the actual parsed requires.
- GE `ZeroTablePreparation.lean`: five gates for actual prefix lowering, clean
  support, protected-cell frame, and moving exponent Hadamards after work preparation.
- GE `ZeroTableLoop.lean`: all 19 gates. Canonical sequence/range Hoare rules compose
  48 cells. `command_lower F env venv` lowers the actual call at F+50.
  `command_eval F env rho h` gives exact mixture and final clean-cell support.
- GE `ZeroTableConclusion.lean`: three gates commuting the record mixture before
  the Hadamards, applying the existing IQFT theorem, and establishing suffix input.
- GE `ZeroTableOutcome.lean`: ten gates for actual final measurement/readout,
  zero event mass, and failure of the parsed 1/8 outcome condition.
- GE `ZeroTableCounterexample.lean`: all 13 gates including the complete theorem.
- `QParamSpec/Hoare/PairSupport.lean` and `ExpMeasureSupport.lean`: shared support
  adapters reused above. Existing semantic owners remain authoritative.
- Shared/actual GE and Cain coset-collapse theorems: full padding cm=bits prepares
  the same uniform state for every residue offset. Independent source limitation;
  the zero-table failure proof does not need this collapse theorem.
- `Basis/PhaseTable.lean`: constructive Boolean ANF involution/evaluation.

## Exact witness and record geometry

bits = cm = gSep = pieceLen = 4; wExp = wMul = W = 1; w = 2; N = Ninv = 15.
ehD = 8; ehM = 4; ehL = 1; nA = 5; numMults = 6; numWinMul = 4; numWin = 1;
tSize = 4; pBase = 0; wBase = 9; addrZone = 18; accBase = 50; addBase = 54;
expWire = 59; recBase = 65; ctrl = 71; recSlots = 207; dim = 279.
Physical record origin: 72. Arithmetic records: 72–263; exponent records: 264–269;
residue records: 270–278. First event word: 264–268. Arithmetic mixture weight is
(1/16)^48 = 2^-192, one factor for each of 192 independent uniform record bits.

## Validation

`success-final-assembly-build.log`: ordinary Loop + Counterexample build EXIT0,
3828 jobs. `success-conclusion-build.log`: ordinary Conclusion EXIT0.
`success-resume-build.log` includes the successful Program rebuild, but also obsolete
failures superseded by those later logs. Do not treat that old log as final status.
`success-resume-compiler-check.log`: all three compiler outputs byte-identical,
zero differ, zero refused.

The source-fresh validation is COMPLETE. `python scripts/build/build_hoare.py` forced
71 binding modules to reread their sources. Its first pass exited 1 solely because
`HoareIQFTReadResources.draft_body_wire_count` needed explicit `(aenv := [])` after
an existing lowering lemma was generalized. That repair passed all three direct
gates, then the final `lake --no-cache build FormalRV.Audit.Hoare` exited 0 with
3977 jobs (`success-validated-build.log`). The initial fresh pass itself also
accepted the complete `parsed_counterexample` clean-proof gate.

All `.prog` hashes stayed unchanged across both builds. The final manifest records
the one changed Lean adapter, every local Lean import in the closure, all FormalRV
`.prog` files, and Lake configuration: 631 local Lean modules, 681 input files.
`SuccessBoundValidation.json` records both exit codes without hiding the initial
failure. Earlier pass manifests remain historical snapshots.

The compiler check was repeated after the final build: all three outputs are
byte-identical, zero differ, zero refused (`success-final-compiler-check.log`).
No build/check process from this resumed pass remains running.

## Next substantive work for a positive theorem

1. Derive coherent lookup arithmetic from the now-parsed `geTableValue` and
   `gePhaseWord` equations. The constructive table regression proves that those
   requirements are inhabited; it is not the generic circuit action theorem.
2. Establish the coherent encoded-data invariant for the supported single-piece
   circuit and compose a quantitative finite-padding error bound. The actual
   relocated-adder nonboundary residue lemma is available in `CosetAdditionValidity`.
3. Replace intermediate rows that assume a zero exponent with contracts usable
   after Hadamards. Preserve arbitrary coherent data through the canonical rules.
4. Use `FactoringReduction.modular_zpow_injOn_support` and the source order guard to
   identify the actual ideal modular-label distribution with the integer-label
   formula. The existing analytic 1/8 theorem alone is insufficient.
5. Transfer the result through the proved circuit error bound to the actual parsed
   1/16 event target. `ArithmeticBudget` proves only the final numerical allocation;
   do not assume the needed distribution or trace-distance estimate.

Details: `SuccessBoundPass.md`, `ModularTableContracts.md`, `SuccessEventAnalysis.md`,
`GEGeomBridgePass.md`. Do not silently add the final probability as a hypothesis.

## Workflow and performance

No commits/staging or goals/automations. Preserve the large shared dirty tree and
unrelated active compiler/QEC work. Run ordinary Lake builds serially. Before final
validation, use `python scripts/build/build_hoare.py`; Lake does not track `.prog` IO.
Do not manually emit oleans. Do not stop other app tasks' processes.

At concrete dim279, broad reduction through c_eval or matrix equalities can exhaust
kernel memory. Prove sequence/covariance equalities at generic dimension and then
instantiate: Preparation's swap_tail, Conclusion's undo_after_mix, and Counterexample's
eval_stages are examples. Avoid broad rfl' across elaborated gadget bodies. Use the
maintained elab_call_idM and normalize evaluated argument lists separately.

The final proof no longer imports obsolete `QParam/Ex5_CallCapture.lean`. That example
has stale proofs after reverse-call support; the core elab_call_idM already supplies
the rule needed here. Its repair is outside the maintained proof dependency graph.
