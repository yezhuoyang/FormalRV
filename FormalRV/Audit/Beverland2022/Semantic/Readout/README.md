# Recycled readout

[RecycledCell.lean](RecycledCell.lean) projects the complete readout cell directly from
the parsed `bvRecycled` body. Its exact lowering includes every classical feedback
rotation, the Hadamard, the recorded measurement, and the reset. The channel preserves
arbitrary coherent spectators and retains the two outcome coefficients.

At global cell index `j = 5*m + i`, the source uses `u = j % nA` prior outcomes.
The feedback guard at distance `d` addresses `R + j - d`, which is bit `u - d` of
the current register's recorded history. Its angle is `-pi / 2^d`, exactly as the
existing source lowering specifies. The phase product on a fixed history branch
is proved equal to the coefficient used by
[AdaptiveReadout.lean](../../../../QParamSpec/Basis/AdaptiveReadout.lean)'s `stage`.
The complete cell's channel is connected to that stage coefficient, including its
output record and reset wire. The record update appends the next bit, preserves prior
bits, and restarts at the source's register boundary. Unit phase entries instantiate
the shared adaptive-kernel isometry theorem.

[Geometry.lean](Geometry.lean) extracts the allocation facts from the parsed top-level
guard. It relates visited cells to their quantum/record bounds, separates every
arithmetic record band from the readout records, and proves readout record injectivity.
The physical record origin must lie above the quantum allocation, as stated in the
geometry theorem. Address separation does not itself prove that a record starts at
zero or that intervening arithmetic preserves its contents.

The shared measurement/reset channel is reused from
[ExpMeasure.lean](../../../../QParamSpec/Hoare/ExpMeasure.lean); the feedback-loop proof
reuses the existing bounded-loop and coherent-pair rules. All 17 gates in
`RecycledCell.lean` pass the Lean verifier. There is no new circuit syntax, evaluator,
axiom, or assumed whole-program correctness.

Remaining obligations are the coherent interleaved multiplication/readout induction,
fresh-record and history-state preservation through the arithmetic windows, transport
of the existing reversed-exponent packing into the adaptive kernel's data labels,
and equality to the intended inverse-Fourier outcome distribution with the arithmetic
error bound. A per-cell channel and a kernel isometry do not discharge those obligations.
