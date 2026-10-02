# Third-loop explicit relative phase


## Explicit third-loop phase products checked, 2026-09-19

The inner and outer coherent families now have explicit finite-product coefficient
formulas. The inner product contains every saved borrow sign. Each outer factor
contains that inner product and the helper X-readout sign on the previous residue.
Numerical window extraction is proved stable under truncating the record prefix.
The coefficients are proved equal to the existing Hoare induction's actual family;
no channel hypothesis, replacement interpreter or branch normalization is introduced.

The combined check passes 148 clean, 57 dependency and 18 contract-use gates.
Seven clean and three dependency checks concern the new phase formulas. All 858
copied import artifacts and the archived 1540-source aggregate were rehashed,
along with three current build metadata files. This is checked development support;
the concurrent source-aware swap build is not certified by this separate check.

The first inner attempt failed only because a rewrite unfolded the first occurrence
of the product instead of both sides. Its failed log is retained. The corrected
inner proof and the first outer proof pass without forbidden proof constructs.

Remaining: relate chronological readings to the source's grouped record band,
prove the opening coherent initialization, consume the stronger final readout,
author and bind the complete conditional parent, then prove reverse cancellation
and final outcomes. This closes the explicit-product identity gap in development,
not an additional authored spec. Whole-paper completion remains zero.

Evidence: `tmp/loop3-phase-products-checked/validation.json`.

## Opening handoff checked, 2026-09-19

The existing draft's coherent opening cascade/lookup/cascade proof now checks,
including use of both supplied callee rows. It preserves the lookup scratch
marginal. The companion admission proof checks too: it reuses the existing
initialization cell guarantee to identify the coherent representative's ready
labels and then uses `ready_entry` for the inner-loop precondition. It does not
infer off-diagonal behavior from basis measurements.

Combined development evidence: `tmp/loop3-archived-init-admission4/state.json`
(21 clean, seven dependency and four use checks). The preceding rewrite/name/scope
failures are retained. Before integration, extend the existing initialization
module rather than create parallel proof implementations. These are parent-proof
support results; no additional authored source row is counted closed.
