# The failure bound over the masks

`hp` of `Compilation/MeanSuccess` bounds, for every pair of scalars, the probability over the masks
that some point addition's window is inexact; `Compilation/Exact/IntEvent` states that event over
integers (`IqIntEx`). This folder bounds it the way the paper does (arXiv:2609.05625v1, appendix
"Failure case analysis"): the random start and the table masks spread each window's pair of points
`(A, T)` over the curve, the per-window mask `R` spreads the square-subtract's target, and each
approximate operation fails on few inputs. The recorded GCD's division and multiplication are the
exception: their failing pairs (`QD`, `QM`) are not bounded here; the paper bounds them by a Monte
Carlo estimate.

| Module | Contents |
|---|---|
| [Count](Count.lean) | `card_window_le`: numbers below `2^n` with a window of bits in a set; `card_shift_le`: inputs sent to values congruent to `x + c` modulo `p`; `Step`, `runVal`, `RunOk`, `card_run`: a run of steps that shift the target fails on at most the sum of the steps' counts. |
| [Ops](Ops.lean) | The modular operations' failing inputs, the other operand fixed: complement, wrap addition, subtraction, the phase comparison (`wrapOk_of_ne`: it fails only when the result's top bits are the addend's), negation. |
| [SquareOps](SquareOps.lean) | The square-subtract's operations: wrap addition and subtraction into a window, local digits, the complement with `K`; their values below the register's top. |
| [SquareRun](SquareRun.lean) | The square-subtract as a run of twenty-six steps (`sqSteps`, `sqSteps_ok`); `card_not_squareSub`: it fails on at most `sqBad` targets; `cmHG_secp`: at secp256k1's constant the registers `H` and `G` never overflow. |
| [Fiber](Fiber.lean) | At most two points per `x`, three per `y`, four pairs per difference of coordinates (a quartic). |
| [Window](Window.lean) | `B = A + T` in coordinates, injective in `A`; the integer run's values from the conditions before them; counting triples; `WinOk` (a window's condition on integers) and its fourteen sites (`sites_of_not_winOk`). |
| [WindowCount](WindowCount.lean) | Each site's count; `card_not_winOk`: a window fails on at most `|T|·p·winA + |A|·|T|·winR + p·4·(QD + QM)` triples `(A, T, r)`. |
