# Fourth-loop modular accumulator, 2026-09-11

Status: source-bound scalar invariant and arithmetic caller pass their Lean checks.
The targeted caller recheck passed 4,005 jobs. Full Audit.Hoare passes **4,584 jobs**, with all 37 source readers refreshed and 1,159 frozen inputs matching.

## Source repair

The previous gLoop4 budget acc0 + W4*730294 < trunc excluded multiple windows
at the lookup's modulus 730295. The step budget forced the accumulator to zero.
The actual arithmetic supports modular addition, so both local source rows now
require a reduced input accumulator and a modulus at least as large as the
lookup modulus. Their ensures explicitly reduce the accumulated value modulo trunc.

Only four clauses in gLoop4/gLoop4Step and an explanatory parent comment changed
in Gidney2025.prog. Circuit bodies, resource formulas, other specs, and source
line endings are preserved. No CainXu, GE2021, compiler or QPPM file changed.
The exact reversible replacements are in loop4-modular-source-changes-2026-09-11.json.
Current source SHA-256: 4d3d18c6d9f8debd070d07b0b511cbde5a290bdbf79712cd04f731f53605e3ef.

## Proved scalar invariant

HoareLoop4Admission reads the lookup summand and output accumulator expressions
from the actual parsed ensures. prefixAccumulator is (acc0 + parsed prefix sum) % trunc.
The checked facts establish:

- Initialization equals acc0 under the source's reduced-input guard.
- Every prefix remains below trunc, so every executed step receives its full guard.
- The actual step output expression equals the next prefix.
- The final prefix equals the actual loop output expression.
- Rebinding acc, cb and tOff leaves the lookup value unchanged, at the same fuel.
- The complete local guards admit all nine windows and every accumulator below
  730295 at that modulus. The old workspace-corruption and padding checks still pass.

The context proof reuses DefEnvCongr and QParamCtxCongr on the six definitions
reachable from lookup4Val. Applying global freshness to every definition would
incorrectly require unrelated table-offset definitions to ignore tOff. No new
expression or quantum semantics were introduced.

This is the scalar part of the loop invariant. It does not yet supply the complete
quantum-state invariant, intermediate tables, workspace, record correlations or phases.

## Proved actual arithmetic segment

HoareLoop4AdderReadout.parsed_pair_fixup lowers and composes the actual arithmetic,
X-readout and five-statement inline add-back. It consumes the maintained child
contracts and derives the intermediate precondition using Triple.seq.
The interrupted version had one incorrect positional application of the lowering
sequence rule; explicit rule application fixes it.

parsed_lookup_modular_addition uses result_encoded_subtraction_mod and concludes
the accumulator expression extracted from gLoop4Step.ensures. It handles both
non-wrapping addition and modular wraparound. The source guard supplies the bounds.
The incoming operand is explicitly the encoded modular-negative subtraction word;
the preceding ANF lookup must still establish that word. The theorem does not
assume or discharge the whole gadget contract. The local source rows still lack
the ANF/table equations that force the supplied arrays to encode lookup4Val.
Those equations must become explicit source requirements and be supplied by the
parents before whole-gadget correctness can be proved.

## Validation and remaining gaps

- The isolated scalar check reparses the production rows and passes, exit 0.
- The production admission, copy/uncopy, arithmetic caller, lookup evaluator and
  corrected-value regression pass clean-proof checks; the caller recheck is 4,005 jobs.
- Full refresh covers 37 readers: 20 rebuilt for the targeted check, then the
  remaining 17 rebuilt for the aggregate, avoiding duplicate cache invalidation.
- No new complete gadget implementation or source row is counted. Missing source
  rows remain Gidney2025 5, CainXu 22 and GE2021 0.
- gOnePrime and higher source rows still use no-wrap bounds and unwrapped sums.
  Their existing admission implication into the repaired local loop still checks,
  but they still exclude the intended multi-window configuration at the actual modulus.
- The complete ANF lookup/table equations, comparison/phase/release composition,
  coherent state handoffs, recursive contract use and Gidney outcome remain open.

The next source repair must propagate modular accumulation through the prime and
top-level rows. Proving local arithmetic does not certify the author's complete
parameter configuration or the final success probability.

## Design finding for follow-up

The fourth-loop spec bindings live inside Resource/Loop3.lean and Resource/Tail.lean.
As a result, these semantic interface checks rebuild substantial resource proofs
before the relevant Hoare modules can be checked. A future refactor should give
parsed source rows a thin shared owner, imported independently by resource and
semantic proofs. This would reuse the existing parser and meanings while reducing
unrelated rebuilds and making source ownership easier to review.

The obsolete lemmas asserting that the current local guards exclude multiple
windows/force accumulator zero were removed when those guards were repaired.
Their counterexamples remain documented in the historical lookup review.
