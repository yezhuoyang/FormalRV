## Newer continuation

See [HANDOFF_ShorCertifiedBounds_2026_09_18.md](HANDOFF_ShorCertifiedBounds_2026_09_18.md) for the accepted shifted carry unit-bound milestone.

# Shor approximation: unit-bound modular-addition certificate

## Accepted scope, 2026-09-16

The actual retained controlled modular-addition callee used by multiplication now has a
unit-bound packet and a production frontend provider. It has the same source and target
programs, generated conditions, scope, record cursor and interval endpoints as the existing
assembly. This covers the symbolic named entry (`site`, `record`, `offset`) with an arbitrary
incoming record map. Outer multiplication-loop entries, shifted MCP and the saved whole-program
`.qppm` correctness theorem remain open. No quantum algorithm was reproved.

The user assigned approximation to this task while the other task develops loop assembly.
All Lean changes in this milestone are additive. The original comparison/modular files,
shared ledger, main Shor handoff, and saved `.qppm` were preserved. No commit was made.

## Reusable method

`CitedPacketDraft.replaceBounds` takes an existing draft and a proved replacement packet for
the same source and target. It requires equality of their scope, record cursor and interval
endpoints, plus a proof that the original conditions admit the replacement. It retains the
original conditions and metadata, adopting only the replacement's proved quantitative
certificate. It introduces no assumed semantics, arbitrary channel, or unproved error claim.

The two exposed comparison CCX copies now use the existing `CitedContractiveForward.runAt`.
The replacement rule preserves their old interfaces. Existing preparation, carry, inverse
carry and scalar-admission proofs compose unchanged. Both new comparison callees prove full
`Bounds.exact` and equality with their original condition predicates.

`ShorSubtractionUnitBounds` proves full unit bounds for the actual subtraction packet,
including both preparations, the retained adder and both nested call levels.

`ShorModularUnitPacket` composes the conditional adder, strengthened comparison, subtraction,
strengthened controlled comparison and already-unit final flag copy, then the actual guard
and retained parent call. Its `unit_conditions` reuses the established scalar theorem through
`unit_conditions_eq`; `unit_metadata` checks all four allocation-interface equalities.

`unit_prefix_bounds` proves that this actual modular-addition prefix leaves every field of a
following packet's budget unchanged, including nonzero approximation error. The previous QFT
and readout milestone is imported by this aggregate. The full QFT error remains explicit;
the outer modular-exponentiation prefix has not yet been assembled.

`ShorModularUnitProvider` registers `unitDraft` under the original exact catalog key.
`unit_frontend_selects` proves that the production frontend returns `unitCalled` with this
provider. Future callers must use this provider/certificate to obtain the stronger bounds;
the previous provider intentionally retains its original certificate.

## Acceptance evidence

- Aggregate: `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularUnitProvider`.
- **4,448 jobs, zero errors.**
- **121 selected exports accepted**, none missing or rejected. This
  includes the earlier approximation foundation and unit-composition milestone, the existing
  forward constructor, and the new modules. Do not add this count to another lane's cumulative
  count: the sets overlap.
- Six new Lean modules, **44 new export gates**, 483 lines.
  Every line is below 100 characters; no proof escapes occur.
- **1030 actual target inputs** match the private build and main checkout.
  The manifest tracks 1077 inputs. No target inputs are unrecorded and no
  elaboration-time literal paths are unresolved. The final build follows its snapshot.
- The independent broad snapshot check also passed with no mismatches.
- Largest sampled worker: 3,732,705,280 bytes (3.48 GiB); no watchdog stops.
  The wrapper uses `LEAN_NUM_THREADS=2`, `-M8000`, and an 8 GiB per-worker watchdog.

Evidence: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-modular-unit-20260916-849/evidence/`

Acceptance files are `ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, `ShorModularUnit.validation.json`,
`ReusableCompilation.source-check.json`, and `static-check.json`.
The validator is the existing validator with only the selected-module list and report name
changed. The warm cache copied from the completed modular build is recorded in `cache-copy.json`;
Lake and final source-provenance checks remain the acceptance gate. Failed intermediate logs
are retained and are not acceptance evidence.

## Continue from here

1. The other task owns actual outer-loop entry and allocation summaries. Supply this unit
   certificate at the exact iteration expressions once that entry transport is checked.
   Equality of numeric evaluations alone does not establish the catalog's syntactic key.
2. Carry the full unit bound through the actual multiplication loop, in-place multiplication,
   shifted MCP and control-copy runs. Reuse the prior primitive and loop bounds.
3. Compose the complete actual prefix with the proved QFT error and unit readout, then transfer
   both quantum and outcome approximation columns to the saved `.qppm` theorem.
4. For the other audited programs, retain inherited source error. The generic replacement
   rule requires a proved packet; the prefix theorem preserves the suffix's entire budget.

No whole-program `ppmSpecSat` theorem is claimed by this milestone. The internal resolved
gadget environment and printed saved-artifact transport remain distinct obligations.

## Build and traps

Workspace: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-approximation-isolated-20260915-849`.
Evidence/scripts: `C:/Users/yezhu/.codex/scratch/FormalRV-shor-modular-unit-20260916-849`.
Snapshot using `snapshot_reusable.py --target FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularUnitProvider` before building. Do not snapshot
while a build is running. Use this lane's `build.ps1`; preserve the other task's workspace.

The initial comparison attempt timed out when the elaborator tried to identify two large
condition predicates automatically. Prove that equality using `qppm_kernel_rfl`, then transport
the admission proof explicitly. Keep existing child definitions locally opaque during new
assembly so elaboration does not repeatedly expand their large allocation terms. Failed
declarations can leave rejected placeholder exports: only a successful aggregate counts.

Previous milestone: `HANDOFF_ShorApproximation_2026_09_15.md` (4,404 jobs, 74 selected exports).
The shared main Shor handoff tracks the other task's modular/loop implementation and evidence.
