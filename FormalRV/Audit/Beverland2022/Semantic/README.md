# Semantic audit

The audit binds the authored translation to parsed source and reuses the existing GE2021
coherent arithmetic proofs. The current proof checkpoint has four parts:

- [Bindings](Bindings/README.md): source presence and closed-environment transport for all
  41 reused arithmetic gadgets, at every elaboration fuel and environment.
- [Preparation](Preparation/README.md): the actual coset calls' coherent actions and the
  composition of both preparations with the control flip.
- [Multiplication](ModExp/README.md): the actual two-pass loaded call's coherent marginal
  action, derived from explicit geometry and table conditions. The parsed source now
  supplies the modular table identity, its word bound and the unlookup identity. The
  existing word map advances the ideal residue set on `GoodIx` coset indices; a
  separate reference-residue theorem identifies the terminal modular label.
- [Readout](Readout/README.md): projection and exact lowering of the actual feedback
  and readout cell, its coherent two-outcome channel and adaptive stage coefficients,
  and history-word updates including register restart. Parsed layout requirements
  establish allocation bounds and separation from arithmetic records.

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
Its current validation outcome is recorded in
[the resource report](../Resource/Reports/Validation.md).

The remaining work is to instantiate the arithmetic conditions at the single-piece paper
parameters, prove the complete separation and fresh-record invariant, compose the recycled
five-qubit-window schedule with the checked feedback/readout cells, and connect the recorded marginal
to the intended factoring event. Source table contents are identified, including the
parsed nonnegative offset-exponent guard. Scalar geometry and input conditions still
need instantiation, and the good-index word transition has not yet been composed with
the full coherent channel and its bad-index approximation bound. The source also carries
the canonical inverse bound; an inverse congruence alone would not imply it.

This checkpoint is not a complete logical-algorithm correctness proof. The unprovided
Appendix F Rust/QIR trace also prevents a trace-equality claim. Neither a successful parse
nor a generated stage discharges these remaining obligations.
