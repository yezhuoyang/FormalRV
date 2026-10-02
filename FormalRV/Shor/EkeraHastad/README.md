# Ekerå–Håstad good-pair probability analysis

This directory contains the reusable mathematical part of the EH analysis. Its probability
formula groups pairs by the integer label `a - b*d`. Connecting that formula to a modular
oracle requires a separate proof about coinciding group labels; the parsed programs and
approximate arithmetic are not identified with this formula by the results here.

## Current proof owners

- `EkeraHastad.lean`: the original `cresid` and `EHGoodPair` definitions.
- `EkeraCombinatorics.lean`: the good-pair count for every `0 < d < 2^m`.
- `../CFS/EkeraLemma7.lean`: constructive interference and exact fibre counting.
- `EkeraEndToEnd.lean`: the existing `ehProb`, `goodOutcomes`, `kPair`, and analytic `1/8` bound.
  The historical filename is retained to preserve definition ownership; no factoring capstone
  is present in this recovered module.
- `NonzeroSuccess.lean`: the full event `EHGoodPair m ell d j k ∧ j ≠ 0` has probability at least
  `1/8` when `1 ≤ ell`, `2 ≤ m`, and `0 < d < 2^m`. Excluding zero is handled in the proof;
  it is not an extra distribution hypothesis.

The mathematical dependencies were recovered from `d76de297^` after consolidation removed
this subtree's Lean modules. Only the required mathematical core was recovered. Earlier
README links to circuit adapters, recovery modules, and oracle capstones described historical
files that are not present in the current tree.

## Recovery by Ekerå's lattice step

The per-run success of the post-processing (Ekerå, ePrint 2017/1122; the papers' "99%" is its
Table 4 simulation) is proved here, for the event the lattice step recovers `d` from.

- `TailBound.lean`: `ehProb ≤ 2^m/(2^{ℓ+1} α²)` (Jordan) and `≤ (41/100)·2^m/(2^{ℓ+1} α²)` for
  `|α| < 2^{ℓ+m-5}` (small angle); the tail beyond `A` is at most `(41/100)(2^{2m}/A² + 2^m/A)`
  plus the Jordan tail beyond `2^{ℓ+m-5}`.
- `Lattice2D.lean`: a shortest vector of `L_j = {(a, y) : y ≡ a·j (mod M)}` has
  `|b|² ≤ 2M + 6√M + 9`, and a disk of radius `R` holds at most
  `πR²/M + 6R/|b| + 2R|b|/M + 1` points of a coset of `L_j`.
- `Recover.lean`: `Recoverable ℓ m d A r₀ j k` (`|α| < A` and no vector of `L_j` shorter than
  `r₀`) fails with probability at most `ehTail ℓ m A r₀`
  (`eh_unrecoverable_le`); a recoverable outcome puts `(d, α)` in the disk of radius `R`,
  `R² ≥ A² + 2^{2m}`, which holds at most `enumBound` candidates (`eh_recoverable_listed`).
- `RecoverEvent.lean`: the sources' `ehRecoverable(…)` and `ehTail(…)`, as parsed, denote
  `Recoverable` and `ehTail`.
- `OffsetReduction.lean`: Ekerå's RSA reduction (App. A.2): `g^{(N−1)/2 − s} ≡ g^d` with the short
  `d = (p − 1)/2 + (q − 1)/2 − s`, and `p + q = 2(d + s + 1)`.

## Remaining program boundary

`NonzeroSuccess.eh_nonzero_good_event_ge_eighth` is an exact theorem about the existing
integer-label formula. It is not a proof of the `.prog` outcome, modular table correctness,
finite-coset arithmetic error, approximate Fourier transforms, or factor recovery from samples.
See `Audit/DesignReview_2026_09_04/SuccessEventAnalysis.md` for the concrete hypotheses and
an order-three example showing why the group-label boundary matters.
