# Shor certified approximation continuation — 2026-09-18

Thread: `01a0a849-aeb7-7760-ae62-4fba9520c722`. User assigned this task the
approximation lane; the other Shor task owns shifted arithmetic admission and assembly.
Previous accepted work: `HANDOFF_ShorModularBounds_2026_09_16.md`.

## Accepted milestone

`FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCertifiedApproximationContracts`
passes a source-snapshotted Lake build: **4,323 jobs, zero errors**.
**83 selected exports accepted**, none missing or rejected.
This adds **16 exports in 5 files**
(336 Lean lines), all strictly under 100 characters.
No proof escape, signature change, or existing Lean source edit.

The three actual shifted retained calls now have full bounds
`Bounds.exact = (error=0, targetAmp=1, idealAmp=1, junkAmp=1)`:

- `!ctl!majChain`: `ShorShiftedMajorityClosed.unit_bounds`.
- `!ctl!umaChainRev` and `!ctl!majChainInv`:
  `ShorShiftedDescendingClosed.unit_bounds`.

They cover the published certificates at arbitrary offset/site/record expressions,
arbitrary incoming CMap and environment, under the existing `k`-free site hypothesis.
Their actual arguments remain `[bits, 2, 3*bits+3, 3*bits+4]`.
No zero-error flag was used to infer amplification.

Each actual call prefix preserves **all four fields** of any following certificate's
budget (`prefix_bounds` in the same namespaces). The suffix is indexed by the actual
returned scope, record cursor and common offset. Its error may be nonzero.

The existing physical admission statements are unchanged. Their conditions remain needed
to obtain semantic packets: data/ancilla/record capacity, dimension, and offset/entry
binder hygiene. Bounds projection does not discharge or remove these conditions.

## Reusable compiler interface

- `FormalRV/QParamSpecPPM/CertifiedLoopBounds.lean`:
  `CertifiedPacket.deriveLoop_bounds` handles both ascending loop constructors;
  `CertifiedBackwardLocal.deriveLoop_bounds` handles descending execution. Both expose
  the **entire Bounds recurrence**, retaining arbitrary per-iteration errors and all
  amplification factors, from the builder's actual successful result and body witness.
- `FormalRV/QParamSpecPPM/CertifiedUnitBounds.lean`: full bounds survive entry transport,
  embedding, retained calls and forgetting backward bookkeeping. Sequence laws preserve
  an approximate neighbor's complete budget; branch composition preserves unit bounds.
- `ShorShiftedCarryUnitBounds.lean`: actual primitive call, ascending/descending loop,
  and all three retained parent-call unit bounds.
- `ShorShiftedCarryBudget.lean`: the actual caller-to-suffix laws.
- `ShorCertifiedApproximationContracts.lean`: aggregate also imports the inverse-QFT
  budget and readout contracts. The previous modular-unit provider remains a separate
  accepted 2026-09-16 checkpoint, not a completed regression in this run.

## Evidence and build

Evidence directory: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-certified-unit-20260918-849/evidence`.

- `ReusableCompilation.build.log` / `.memory.json`: accepted full build.
- `ShorCertifiedApproximation.validation.json`: selected exports, source provenance.
- `ReusableCompilation.sources.json`: snapshot manifest.
- `ReusableCompilation.source-check.json`: post-build source hashes.
- `static-check.json`: source hashes, line lengths, forbidden-proof scan.
- `cache-copy.json`: 519
  source-identical dependency modules reused as warm caches; Lake still checks them.

Actual target inputs: **905**; manifest inputs:
**952**. Source mismatch report: [].
Peak worker RSS: **2,138,124,288 bytes**; no watchdog stop in the accepted build.

`certified-unit-01` was deliberately stopped to reuse completed matching dependency caches.
Its stop reason and manifest are retained; it is not acceptance evidence.
`certified-unit-02` found two missing type annotations (`Scope` and `QParamPPMAST`) in
new projection statements. The corrected interfaces pass in the accepted build. The failed
attempt and its deliberate early stop are retained; no semantic statement was weakened.
`certified-unit-03` accepted all 16 new exports, but was stopped during the unchanged
legacy multiplication rebuild. The final aggregate was scoped to the additive compiler
interfaces, actual shifted carry calls, QFT budget and readout. No theorem was weakened;
the old modular-addition regression was not completed or counted in this acceptance.

Own build workspace remains
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-approximation-isolated-20260915-849`.
Run snapshot with `--target` before every build; scripts in `C:/Users/yezhu/.codex/scratch/FormalRV-shor-certified-unit-20260918-849`.
`LEAN_NUM_THREADS=2`, Lean `-M8000`, watchdog only on own workers. No commit made.
The shared Shor handoff and ledger were not edited.

## Remaining gap and next step

**No saved whole-Shor .qppm correctness theorem exists yet.** Whole-program coverage
remains 8/10. The new results close shifted-carry amplification, not shifted modular
addition, multiplication/MCP, saved normalization, or the final approximate target spec.

The other task's sections84-85 record scratch shifted-adder zero-error/metadata proofs,
accepted masked and conditional-addition physical admission, and shifted-constant contracts.
Shifted comparison is in progress. Its zero-error results must still receive full unit
bounds. Reuse these loop/call projections when those certificates are published; do not
flatten loops or try reducing an unknown symbolic hygiene decision with rfl.

The original source approximation must survive final transport. The imported inverse-QFT
proof retains `phaseError n`, and `full_fits_budget` bounds it by the artifact's declared
synthesis allowance. These local unit contracts prevent arithmetic from multiplying that
error; they do not erase QFT truncation or source-spec error.
