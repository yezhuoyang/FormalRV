# Recycled readout

[RecycledCell.lean](RecycledCell.lean) projects the Hadamard, measurement, and reset suffix
directly from the parsed `bvRecycled` body. Presence, exact lowering, and the two-outcome
coherent channel are proved. The fresh output record and disjoint quantum/record wires
are explicit hypotheses; spectator coherence and the Hadamard signs are retained.

The shared channel lemma lives in
[ExpMeasure.lean](../../../../QParamSpec/Hoare/Measure/ExpMeasure.lean).
The preceding feedback rotations, their prior-record invariant, the loop composition,
and equality to the intended Fourier outcome distribution remain to be proved.
