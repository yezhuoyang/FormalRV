# Gidney2025 final-window repair — 2026-09-08

## Program defect and author intent

The canonical `Gidney2025.prog` used `cxCascade(w1, ...)` at both ends of
each `tailAfterPrimes` phase-address window. Its guard admits a partial final
window: `m <= W1*w1 < m+w1`. When `m` is not divisible by `w1`, the old calls
copy wires beyond the exponent band. Such wires are not constrained to zero
by the local tail contract. A separate layout gap does not establish their state.

Both calls now use `min(w1, m-j*w1)`. This matches `gLoop1` and the author reference
`Library/2505.15917/source/assets/gen/detailed_example_code.py`, lines 93–96 and
122–125: `Q_exponent[j * conf.window1 :][: conf.window1]` clips at the register end.
This finding concerns the FormalRV translation, not a proved defect in the paper.
The language, interpreter, gadget parameters, and source pre/post claims are unchanged.

## Source-bound semantic check

`Gidney2025/HoareTailWindow.lean` extracts both calls from the actual parsed
`tailAfterPrimes` body. `parsed_copy` and `parsed_uncopy` pin that extraction;
the match fallbacks cannot silently turn a changed source into a successful proof.

- `geometry` derives window coverage, separation, and dimension bounds from the
  actual parsed tail guard.
- `copied_control_bounds` proves every copied control lies in the exponent band,
  every target is in dimension, and the full cross-index separation condition.
- `copy_pre_of_tail` discharges the complete parsed coherent `cxCascade.pre`,
  including its universally quantified amplitude binder.
- `copied_address` proves the copied low bits and zero extension to the full
  address width, using the existing `cascActS_at` and `cascActS_off` lemmas.
- `parsed_copy_lower` uses the maintained actual-call lowering for `cxCascade`.
- `copy_family` transports complete coherent densities using the existing
  `BasisAct`, `superOf_transport`, and gate-channel semantics. It retains
  off-diagonal terms and arbitrary spectator basis assignments.
- `parsed_copy_channel` combines actual source lowering, callee admission, and
  the channel action for every executed window.

The two regressions exhibit `W1=2, w1=2, m=3, j=1`: the old width reads exponent
offset 3 and can copy a set padding bit into the address; the clipped width
leaves that address bit zero. This is a counterexample to the old copy behavior,
not a claimed counterexample to the full program's success probability.

## Resource repair

The source's `cliffTail` now charges `2*min(w1,m-j*w1)` per window for the two
copies. `Resource/Tail.lean` updates its pinned AST, actual elaborated cost proof,
and parsed resource-expression evaluation together. The maintained witness's
Clifford cost falls from 120 to 118; its Toffoli, T, and measurement counts remain
4, 28, and 10. The two independent table controls are 94, 110, and 86 with one
or both tables zero. No new cost model or replacement circuit semantics is used.

## Validation

The full `Audit.Hoare` aggregate passes **4,425 jobs, exit 0**, in
`tail-preparation-final-aggregate-1.log`. The current canonical G25 source SHA256 is
`5B01933B5370298B9B4C2071FBD1A980DD1F0B0D0A3C9614095C63479E77F4C3`.
Failed direct attempts remain in `tail-window-check-*.log`; only a complete
exit-zero check and the refreshed aggregate count as successful validation.
The complete direct checks pass in `tail-window-check-6.log` and
`tail-resource-check-1.log`. The first refresh build caught a loop-index
normalization error in the resource adapter; the corrected direct check and
final aggregate both pass. Clean-proof and source-dependency gates pass.

## Remaining semantic boundaries

This repair closes the out-of-band copy defect and its caller admission/channel
obligations. It does not prove the complete tail or another full gadget spec.
This tail repair adds zero full gadget blocks. The same continuation separately
closes two CainXu preparation blocks, recorded in `PreparationDischarge_2026_09_08.md`.
The previous `powerProductRelease.parsed_block` is not counted again.

The tail still reads Z-reset records instead of the deferred lookup-release
X masks and selects the wrong table passes. `gUnloop3` also omits saved compute
phase contributors. Coherent intermediate rows cannot forget those correlated
records before correction. Repair must retain the pending phase relation through
the owning scope and resolve it with the existing measured composition rules.
The conditional `gPrimes` chain does not prove those implementations.

The complete G25 outcome, implementation-table/`ehLogD` connections, approximation
and success bounds, and recursive gadget closure remain open. CainXu's conditional
top semantic chain is retained; its recursive gadget implementations also remain
open. No `.qppm`, `.sysprog`, or compiler artifact was edited by this continuation.
