# Printed QFT/readout at caller entries

## Scope and status

The printed QFT/readout suffix now has a certificate at an arbitrary caller offset,
ancilla cursor and record cursor. Local checks completed for all 86 new guarded
exports. The 26 published modules contain 1,537 Lean lines, each under 100 characters.
The fresh repository aggregate passed: **4,292 jobs, exit 0, all 86 new exports accepted**.
Target inputs and snapshot hashes match; the detailed validation is below.

**Whole Shor remains OPEN.** This does not attach the actual printed multiplication
certificate, close the first two statements, or prove either final saved-file spec.
The saved `.qppm` is unchanged. The ledger's 8/10 whole-program status is unchanged.

## Interfaces for the arithmetic/assembly lane

- `ShorPrintedQftAt.called`: the actual retained `qftInv(m, 0)` call in
  `ShorPrintedReadout.printedContext`, at any `Scope`, `Cursor` and offset;
  source/target fuel 33/129. Caller site expressions must be fresh for `i` and `s`.
- `ShorPrintedQftAt.physical_admission`: the QFT's actual generated conditions,
  discharged from scalar register separation and caller-expression freshness.
- `ShorPrintedQftAt.exits`, `site_fresh`, `record_fresh`, `record_value`, `intervals`:
  exact syntactic exits and their scalar projections. Use these equations instead
  of replacing an allocator AST by a numerically equal expression.
- `ShorPrintedQftAt.afterPrefix` and `composed_bounds`: append the actual retained
  call after any printed-context prefix of sufficient fuel. The conclusion keeps
  `Bounds.seq prefixBounds qftBounds`; it does not discard prefix error/amplification.
- `ShorPrintedTailAt.certificate`: the two actual QFT/readout statements, source and
  target fuel 34/130, at arbitrary caller entries. Readout uses the QFT's real exits.
- `ShorPrintedTailAt.admission`: all conditions for that suffix.
- `ShorPrintedTailAt.full_bounds`: `(phaseError(m), 1, 1, 1)` for any environment.
- `ShorPrintedTailAt.fits_budget`: this actual error is bounded by the existing
  synthesis-budget expression in `ShorQftError.budgetContext`. The previously proved
  budget supply/interpretation facts remain applicable.

For `m = env("m")` and `rec = env("rec")`, suffix admission requires freshness of
`i,s` in the incoming offset, site and record expressions, and:

```text
off + m <= rec
rec + 2*m <= D
D + site + 3*m + 9*(m/2) <= R
R + record + 9*m + 27*(m/2) <= M
M < dim
```

These are compiler resource conditions. Final source-spec error transport still
has to retain the source approximation allowance in addition to compiler error.

## Reusable framework work

`CertifiedControlledDrop`, `CertifiedControlledDropLoop`,
`CertifiedControlledDropLoopRules` and `CertifiedControlledDropLoopWidth` expose the
existing controlled-Rz truncation rule as an arbitrary-entry packet certificate.
They preserve the printed triple-no-op spelling, every component of the bound,
loop error accumulation, conditions, intervals, exact exits and syntactic widths.
The four modules contribute 12 of the new exports. No quantum algorithm was reproved.

The QFT uses small normalized-run certificates for the actual printed Hadamard and
swap, then existing certified loop and retained-call constructors. It does not
expand the preceding arithmetic program to establish the suffix.

## Evidence and operational details

Task/evidence root:
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-saved-closure-20260918-849`.

- Local sources: `qft-entry/`; completed check logs: `qft-entry-evidence/`.
- Publication inventory: `qft-entry-evidence/publication.json`.
- Main source hashes and width/prohibited-token scan: `qft-entry-evidence/static-check.json`.
- Pre-publication backup: `qft-entry-prepublication-20260918-182735/`.
- Aggregate target: `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAtContracts`.
- Own build workspace: `FormalRV-shor-approximation-isolated-20260915-849` under scratch.
- Fresh `--target` snapshot: 927 files, 896 modules, 19 stamped readers, no unresolved paths.
- Build log: `qft-entry-evidence/ReusableCompilation.build.log`.
- Validator: `validate_qft_entry.py --evidence-dir <task>/qft-entry-evidence`.

No existing Lean file was overwritten, and no commit was made. The arithmetic lane
continues separately; see the latest sections of `HANDOFF_ShorQppm.md`.

## Traps caught during these checks

1. After `simp`, `qppm_kernel_rfl` can reject a displayed equality because its type
   carries metadata. `change _ = targetBody` before the tactic fixed the target pin.
2. A reversal condition proof timed out while matching a literal record pitch.
   Keep `recordStep.eval env []` in the `change` goal, then rewrite the already-proved
   `record_step` equation. This avoids recomputing the large printed syntax.
3. That timed-out declaration still produced an `ACCEPTS` line with an empty axiom
   list. The check had exit 1 and an explicit timeout. It is not valid evidence.
   Require a successful completed check/build, no errors/rejections, and matching
   sources; guard counts alone are insufficient.
4. Normalize the loop-bound hypothesis explicitly before `omega`; an opaque
   context projection can otherwise be treated as a different arithmetic atom.

All failed and diagnostic logs are retained. Only completed successful final checks
are counted; diagnostic files were not published.


## Printed QFT/readout at caller entries validated (2026-09-19T01:54:14.026011+00:00)

`ShorPrintedTailAtContracts` completed its fresh repository aggregate:
**4,292 jobs, exit 0; all 86 new selected exports accepted**.
No missing/rejected exports, unresolved literal inputs, unrecorded target inputs,
or source/snapshot mismatches in the target closure were reported. The snapshot
records 927 inputs; the target closure has
866 inputs. Largest observed worker: 3,609,092,096 bytes;
no memory stops. All 1,537 new Lean lines are under 100 characters.

The actual printed `qftInv(m, 0)` call and following readout now have a composed
certificate at arbitrary incoming site and record cursors, with physical
conditions discharged from stated resource inequalities and freshness facts.
The complete bound is `(phaseError(m), 1, 1, 1)` and its
error fits the saved synthesis-budget expression with the explicit truncation
array supplied. Prefix composition preserves the prefix's complete bound.
Four reusable `CertifiedControlledDrop*` modules contribute 12 of the 86 exports;
the remaining exports certify the actual printed suffix. No algorithm was reproved.

Interfaces, scalar admission conditions, exact exits and debugging traps:
`HANDOFF_ShorQftEntry_2026_09_18.md`. Evidence under scratch
`FormalRV-shor-saved-closure-20260918-849/qft-entry-evidence/`:
`ShorPrintedTailAt.validation.json`, `ReusableCompilation.sources.json`,
`ReusableCompilation.build.log`, its memory report, and `static-check.json`.

- Manifest SHA-256: `e0feba1590420e4206bcfcc6bc39ba564ae182cd4f9c750813447e493e629ad4`
- Build SHA-256: `bd266c2e4d139997a1d8082b31a636d34b95e97a3ed6817a5c133242bc51a6d0`

**Whole Shor remains OPEN; ledger coverage stays 8/10.** The saved `.qppm` was
not edited. Printed arithmetic composition and the final parsed target quantum
and outcome specifications are still required. This suffix certificate is ready
for the actual arithmetic exits; it is not a whole-program certificate.
