# Semantic audit

The audit binds the authored translation to parsed source and reuses the existing GE2021
coherent arithmetic proofs. The current proof checkpoint has four parts:

- [Bindings](Bindings/README.md): source presence and closed-environment transport for all
  41 reused arithmetic gadgets, at every elaboration fuel and environment.
- [Preparation](Preparation/README.md): the actual coset calls' coherent actions and the
  composition of both preparations with the control flip.
- [Multiplication](ModExp/README.md): the actual two-pass loaded call's coherent marginal
  action, derived from explicit geometry and table conditions.
- [Readout](Readout/README.md): projection of the actual recycled readout suffix, exact
  lowering, and its coherent two-outcome channel, including the record write and reset.

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
Its current validation outcome is recorded in
[the resource report](../Resource/Reports/Validation.md).

The remaining work is to instantiate the arithmetic conditions at the single-piece paper
parameters, prove the complete separation and fresh-record invariant, compose the recycled
five-qubit-window schedule with its feedback rotations, and connect the recorded marginal
to the intended factoring event. Table correctness, inverse bounds, approximation/error
allocation, and input-size conditions need explicit instantiation. In particular an inverse
congruence does not imply the canonical inverse bound required by the coset row.

This checkpoint is not a complete logical-algorithm correctness proof. The unprovided
Appendix F Rust/QIR trace also prevents a trace-equality claim. Neither a successful parse
nor a generated stage discharges these remaining obligations.
