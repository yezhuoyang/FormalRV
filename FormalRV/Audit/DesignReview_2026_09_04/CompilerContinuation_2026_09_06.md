# Compiler continuation, 2026-09-06

This note follows `CompilerBoundaryRepair.md`. It records the bounded-allocation repair and its proof boundary; it does not claim the Shor success theorem or final emitted-artifact validation.

## State on resuming

The maintained CoherentPPM and scoped-call loop allocators were unchanged from the prior validation manifest. The GE2021 `.qppm` was still the older artifact: it lacked the newer padding and noncollision requirements and retained the old `1/8` outcome. The `.qppm` declaration must therefore be regenerated and rebound before an artifact-level correctness claim can be made. The parent task owns that work.

There was no separate maintained safe route around the rejection. `ScopedFromQppm.lean:24` calls `inlineCallsScoped`; `CheckedCompilation.lean:91` requires the actual source compiler equation. The reversible-only alternate compiler does not support the full GE2021 program. Bypassing the varying-footprint guard would lose a necessary allocation condition.

## One shared arithmetic owner

`QParam/ExprBounds.lean:25` now implements a conservative `upperBound v hi e`. Its public theorem at line 59 proves both facts needed by consumers:

1. The returned expression has no free occurrence of `v`.
2. For every environment and every `k < eval hi`, the value of `e` under the loop binding `v := k` is at most the returned expression evaluated outside that binding.

The implementation preserves binder-independent syntax verbatim. Addition and multiplication compose bounds. Dependent natural subtraction, division, and remainder retain the left/numerator bound; this remains sound at denominator zero. Powers use a positive base bound and an exponent bound. A conditional bounds both branches. When construction requires a bound on a dependent array or record read, it refuses the expression: a read's value cannot be bounded from its index alone. Reads in an ignored denominator or condition do not require such a bound. A dependent expression is refused when the supplied upper limit itself captures the eliminated binder.

This is an arithmetic fact about the existing `GExpr.eval`, not a new evaluator, language, or quantum semantics. Direct Lean checking passed, the four public declarations passed `#verify_clean`, and the parent task's ordinary build of this owner passed.

## Consumers and exact proof graph

`Descent/CoherentPPM.lean:653` defines `loopFootprint` by mapping the shared upper bound through the existing closed-expression folding function. The theorems at lines 657, 667, and 677 prove binder freedom, the per-iteration bound, and exact preservation of the previous uniform-loop syntax. The three actual compiler loop cases reserve this pitch, retain the existing lower-bound/base capture checks, and advance by the loop's iteration count. This module passed direct Lean checking (`coherent-bounds-direct2.log`).

`QParamPPM/ScopedCalls.lean:96` uses the same successful pitch selection for scoped call allocation; its two other loop forms use the same helper. It does not invent a separate arithmetic estimator.

`QParamPPM/PendingDerivation.lean:53` and `QParamSpecPPM/PendingCertificate.lean:172` retain an explicit equation identifying the actual selected pitch. Their child placements and returned cursors use that exact expression. The compiler graph and semantic certificate remain separate obligations: a proved arithmetic allocation ceiling does not supply a missing gadget semantic proof or a resource-cleanliness hypothesis.

The parent's parallel repair of `QParamPPM/ToCirc.lean:497` uses the same arithmetic owner for record pitch. The actual allocator checks successful bound construction; the total `mWidth` fallback is not a certificate that an unsupported expression is allocatable. Existing enclosing separation and hygiene obligations remain relevant.

The proof graph and scoped-call owner subsequently passed direct Lean checks (`pending-bounds-direct.log` and `scoped-bounds-direct.log`). The graph's soundness, completeness, and two compiler equivalence theorems print only standard Lean axioms. The ordinary build also passed for `PendingCertificate` and all four migrated constructor callers: `DJ/OracleLoopCertificate`, `Primer/NparHCompilerCertificate`, `Primer/RzLadderPendingCertificate`, and `CompilationApproximation_2026_09_05/ApproximateMeasurementCertificate` (see `bounded-certificates-build.log`). Final aggregate-build and emitted-artifact status belongs in the parent validation record, not an inference from these local checks.

## Follow-up boundary

The repaired source compiler can conservatively overallocate. Tight resource bounds require either sharper proved arithmetic bounds or source geometry constraints; a loose safe pitch should not silently be substituted into an advertised exact resource count. GE2021 compiler acceptance, output comparison, `.qppm` freshness, declared-error binding, and full Shor success must each be checked on the final artifacts.

The independently confirmed OCaml division-bound counterexample from the previous note is being repaired by the parent task, with its own allocation regression. This note does not assume parity between the two emitters until their actual outputs have been compared.
