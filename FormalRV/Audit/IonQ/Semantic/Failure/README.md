# The failure bound over the masks

`hp` of `Compilation/MeanSuccess` bounds, for every pair of scalars, the probability over the masks
that some point addition's window is inexact; `Compilation/Exact/IntEvent` states that event over
integers (`IqIntEx`). This folder bounds it the way the paper does (arXiv:2609.05625v1, appendix
"Failure case analysis"): the random start and the table masks spread each window's pair of points
`(A, T)` over the curve, the per-window mask `R` spreads the square-subtract's target, and each
approximate operation fails on few inputs.

The recorded GCD's division and multiplication are counted too. On a record of `u` that is exact
and generic (`GcdCount.RecGen`), the replay of `v` is `v/u` (or `v`) times the record up to its
first failing step, whose registers then lie in a window of the field: it fails on at most
`1 + (nS − 1)·betaD` inputs `v`, `betaD = 2^226 = 2^-30·2^256` at the paper's point
(`GcdCount.card_QD_le`, `card_QM_le`). What is not bounded is the record itself: the inputs `u`
whose binary GCD with `p` overruns its shrinking registers, wraps, does not reach `(1, 1)` within
`3·gG` steps, or has a register zero modulo `p` where a step cannot represent it (`GcdCount.RB`, a
statement about the GCD of `p` and `u` alone). The paper bounds the whole GCD's failures by a
Monte Carlo estimate, `0.000149304` of the pairs. With that fraction as the premise on the whole
GCD (`QD`, `QM`) the bound is `0.03344486 ≤ 0.03346` (`Secp.pf_secp`;
`Compilation/MeanSuccess.ionq_mean_at_point_masks`: the paper's `0.4066`); with it as the premise on
the records alone (`RB`) and the replays proved, `0.03352851 ≤ 0.03353` (`Secp.pf_rec_secp`;
`Compilation/MeanSuccess.ionq_mean_success_at_point`: `0.4065`).

`RB` is zero at another parameter point of the same circuit (`GcdWorst.rb_worst`): when the record
compares whole registers, keeps them at least `min(n + 2, 2n + 2 − k)` bits wide at step `k`,
runs `2n` steps and swaps zero and `p` in the replays' first `n` steps, the record of every input
is exact and generic. The argument is the record's worst case: `u·(w − u)` halves at each step,
so `w − u` is zero by step `2n` and the pair is `(1, 1)`. The paper's point fails each of these
conditions; [IonQFixed](../../../IonQFixed/README.md) is the point that meets them.

| Module | Contents |
|---|---|
| [Count](Count.lean) | `card_window_le`: numbers below `2^n` with a window of bits in a set; `card_shift_le`: inputs sent to values congruent to `x + c` modulo `p`; `Step`, `runVal`, `RunOk`, `card_run`: a run of steps that shift the target fails on at most the sum of the steps' counts. |
| [Ops](Ops.lean) | The modular operations' failing inputs, the other operand fixed: complement, wrap addition, subtraction, the phase comparison (`wrapOk_of_ne`: it fails only when the result's top bits are the addend's), negation. |
| [SquareOps](SquareOps.lean) | The square-subtract's operations: wrap addition and subtraction into a window, local digits, the complement with `K`; their values below the register's top. |
| [SquareRun](SquareRun.lean) | The square-subtract as a run of twenty-six steps (`sqSteps`, `sqSteps_ok`); `card_not_squareSub`: it fails on at most `sqBad` targets; `cmHG_secp`: at secp256k1's constant the registers `H` and `G` never overflow. |
| [Fiber](Fiber.lean) | At most two points per `x`, three per `y`, four pairs per difference of coordinates (a quartic). |
| [Window](Window.lean) | `B = A + T` in coordinates, injective in `A`; the integer run's values from the conditions before them; counting triples; `WinOk` (a window's condition on integers) and its fourteen sites (`sites_of_not_winOk`). |
| [WindowCount](WindowCount.lean) | Each site's count; `card_not_winOk`: a window fails on at most `|T|·p·winA + |A|·|T|·winR + p·4·(QD + QM)` triples `(A, T, r)`. |
| [Masks](Masks.lean) | `MaskedArrays`: the paper's arrays; `winInt_of`: a good window on integers is the model's; `iqPt_traj`: on the integer event the trajectory is the masked point, affine; `first_bad_window`. |
| [Sample](Sample.lean) | The paper's masks (`S0`, `MT`, `Omega`); `card_bad_le`: a window's bad samples sent injectively to the other masks and a failing triple; `hp_masks`: the failure bound over the masks, uniformly weighted. |
| [GcdBad](GcdBad.lean) | A step of the division and of the multiplication on reduced registers is exact and leaves no sign outside `DivBad`, `MulBad` (`divStep_ok`, `mulStep_ok`): each disjunct places one residue (`B`, `A ± B`, `A ± 2·B`, `2·B`) in a window (`Bad9`, `Bad3`, `OddLow`, `TopBad`, within `2^(n − del)` of the top), or asks both registers zero. |
| [GcdCount](GcdCount.lean) | `card_divBad`, `card_mulBad`: a step fails on at most `betaD`, `betaM` nonzero multipliers of the record's registers; `divAB_state`, `mulAB_state`, `div_first_bad`, `mul_first_bad`: up to its first failing step a replay is the record times `v/u` or `v`; `RecGen`, `RB`; `card_QD_le`, `card_QM_le`: `QD ≤ RB·p + (p − 1)·(1 + (nS − 1)·betaD)`, `QM` likewise. |
| [GcdWorst](GcdWorst.lean) | `exStep`, `exUW`: the record on integers; `recStep_ex`: a step of the circuit's record is that step when its registers fit, are odd, do not wrap and the comparison is as wide as the registers; `WInv`, `wInv_step`: odd registers, `u ≤ w ≤ 2x + p`, coprime, `u·(w − u)·2^k ≤ p·2x`, and the two phases (no subtraction yet: `u = p`; after it: `u < p`, `w ≤ p`, `w = p` only before step `n + 1`); `exUW_end`: `(1, 1)` from step `2n`; `WorstPar`, `recExact_worst`, `recGen_worst`, `rb_worst`: at such parameters `RB = 0`. |
| [Secp](Secp.lean) | `winFacts_secp`, `winA_secp`, `winR_secp` (on secp256k1's field, `Exact/AddValue.IqField`); `pf_secp`: at most `0.03346` at the paper's point, given the two GCD fractions; `gcdFacts_secp`, `betaD_secp`, `betaM_secp`; `pf_of_rb`: the bound with the replays' pairs bounded by a records' fraction `ρ`; `pf_rec_secp`: at most `0.03353`, given the records' fraction alone. |
