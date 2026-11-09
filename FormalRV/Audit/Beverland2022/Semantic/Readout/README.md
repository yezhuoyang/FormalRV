# Recycled readout

[RecycledCell.lean](RecycledCell.lean) projects the complete readout cell directly from
the parsed `bvRecycled` body. Its exact lowering includes every classical feedback
rotation, the Hadamard, the recorded measurement, and the reset. The channel preserves
arbitrary coherent spectators and retains the two outcome coefficients.
The feedback, suffix, and complete cell retain this lowering through the canonical
elaboration path at sufficient fuel, under any lowering environment. Record addresses
remain absolute and quantum addresses receive the physical offset.

At global cell index `j = 5*m + i`, the source uses `u = j % nA` prior outcomes.
The feedback guard at distance `d` addresses `R + j - d`, which is bit `u - d` of
the current register's recorded history. Its angle is `-pi / 2^d`, exactly as the
existing source lowering specifies. The phase product on a fixed history branch
is proved equal to the coefficient used by
[AdaptiveReadout.lean](../../../../QParamSpec/Basis/Readout/AdaptiveReadout.lean)'s `stage`.
The complete cell's channel is connected to that stage coefficient, including its
output record and reset wire. The record update appends the next bit, preserves prior
bits, and restarts at the source's register boundary. Unit phase entries instantiate
the shared adaptive-kernel isometry theorem.

The source phase also has the exact closed form
`exp(-2*pi*i*(p mod 2^u)/2^(u+1))`. The shared stage/kernel conjugation lemmas
preserve the input and outcome word order. The source-derived mathematical kernel
is proved equal to `star (fourierK w r x)` for every width `w`, outcome `r`,
and input word `x`. The proof reuses the existing negative Fourier phase laws through
the shared `kern_phase_character` theorem; it assumes no kernel-correctness premise.
This fixes the sign and exact coefficient without reversing the outcome word.
Connecting the interleaved source program to this kernel remains a separate obligation.

[Geometry.lean](Geometry.lean) extracts the allocation facts from the parsed top-level
guard. It relates visited cells to their quantum/record bounds, separates every
arithmetic record band from the readout records, and proves readout record injectivity.
It identifies the exact arithmetic record span and derives every premise of the
shared `RMGeom` layout for each multiplication from the actual top-level guard.
`beverland_multiplication_fields` gives the guard's fixed widths and register separations as numbers.
The physical record origin must lie above the quantum allocation, as stated in the
geometry theorem. Address separation does not itself prove that a record starts at
zero or that intervening arithmetic preserves its contents.
The outer loop bound is also projected from the source, and the top-level guard
fixes its window count. Flattening the actual full and partial readout windows
visits exactly `0, ..., nA + ehL - 1`, in order and once each; no padding bit is read.

[Preservation.lean](Preservation.lean) supplies the state interfaces separately:
the proved preparation labels admit the first multiplication and start records at
zero; multiplication preserves all readout labels and arbitrary coherent families after
forgetting only its fresh arithmetic records; each readout/reset branch preserves the
next multiplication's admission.
The mathematical five-bit reference window has the required reversed bit order,
including windows that cross the exponent-register boundary. Establishing its
relation to the live recycled wires remains part of the loop induction. General
workspace and frame lemmas live with `mrPreN` and `rmQN` in the shared GE arithmetic modules.

The same module projects the actual per-window `hadamards` call from the source. For
any coherent input family with all five recycled wires clear, its channel creates the
uniform superposition on the active `min(5, nA + ehL - 5*m)` wires, with the exact
`hadS` amplitudes. Every output branch retains readout records, keeps inactive
final-window controls at zero, and preserves multiplication admission. These are local
state results: the loop induction must establish their clear-wire and admission premises
at every iteration.

[Window.lean](Window.lean) projects and lowers the complete inner readout loop from
the same source, including the final partial window. Its channel is proved as a finite
sum over all recorded outcome words. Each coefficient composes the verified cell
factors, with the source modulus selecting the correct prior history when a window
crosses the exponent-register boundary. Each output label keeps earlier records and
inactive wires, writes every new outcome, and clears every active recycled wire.
The family version permits arbitrary coherent spectator pairs and different prior
histories on different classical branches. Initial history and fresh outcome records
remain explicit input conditions. The resulting labels reset all five recycled
wires when inactive padding starts clear, preserve next-multiplication admission,
and commute with forgetting the disjoint arithmetic record band.

[Cycle.lean](Cycle.lean) projects the actual outer-loop body and fixes all 18
arguments of its multiplication call. The canonical elaboration and lowering
produce precisely the reload, verified multiplication, and complete readout
commands. The composed channel is an exact sum over the two coherent reload
indices and the recorded outcome word; it discards only the current arithmetic
record band and retains every readout record. The multiplication action is
obtained from its existing proof, with no supplied implementation or channel
correctness premise. Geometry, valid tables, initial arithmetic admission, five
clear recycled wires, common prior history, and fresh output records remain
explicit input conditions. Establishing them at every iteration and relating
these labels to the reference algorithm remain outer-loop obligations.

The shared measurement/reset channel is reused from
[ExpMeasure.lean](../../../../QParamSpec/Hoare/Measure/ExpMeasure.lean); the feedback-loop proof
reuses the existing bounded-loop and coherent-pair rules. Validation is recorded in
[the audit report](../../Resource/Reports/Validation.md). There is no new circuit syntax, evaluator,
axiom, or assumed whole-program correctness.

Remaining obligations are the coherent interleaved multiplication/readout induction,
including the clear-wire and admission invariants and the history-dependent amplitudes;
the resulting outcome marginal's equality to the intended inverse-Fourier distribution;
and transport of the arithmetic error and factoring-success bounds. The proved local
reload, preservation and bit-order interfaces, complete source-cycle channel, and
exact mathematical Fourier kernel do not by themselves establish that outer iteration.
