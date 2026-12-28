import FormalRV.Audit.IonQ.Semantic.Failure.GcdWorst
import FormalRV.Audit.IonQFixed.Semantic.Failure.Point
import FormalRV.Audit.IonQFixed.Semantic.Compilation.MeanSuccess

/-!
# Build target `FormalRV.Targets.IonQFixed`

The IonQFixed construction: the program of the IonQ audit (`FormalRV/Audit/IonQ/IonQ.prog`, its
stage `IonQ.qppm`) at a parameter point where its binary GCD is exact on every input.
`IonQ/Semantic/Failure/GcdWorst.rb_worst` proves that the record of every input is exact and generic
when the record compares whole registers, keeps them as wide as its worst case, runs `2n` steps
and swaps zero and `p` in the replays' first `n` steps; `Failure/Point` decides these conditions at
the point (`rb_fixed`: `RB = 0`) and bounds the failure rate by `1.08·10⁻⁴` with nothing assumed of
the GCD (`pf_fixed`); `Compilation/MeanSuccess.ionq_fixed_mean_success_at_point` gives the mean
success over the paper's masks, at least `val` with `val·e ≤ 0.65665` for a fault budget
`Λ ≤ log e`. The budget is a premise: no listing of the program exists at either point.

Build it with `lake build FormalRV.Targets.IonQFixed`. It is part of `FormalRV.Targets.All`, not of
the default target.
-/
