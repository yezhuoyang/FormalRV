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
  and history-word updates including register restart. The feedback phase has an exact
  Fourier-angle formula. Parsed requirements establish the shared multiplication layout
  and exact record spans; preparation, arithmetic and readout preserve the stated
  admission/history interfaces. A reference-window identity fixes reversed exponent-bit
  order; relating that reference to the live recycled wires still needs the loop induction.
  The actual source reload creates the uniform active window from five clear wires,
  retaining inactive controls, readout records and arithmetic admission.
  The complete parsed readout loop now has an exact finite-outcome channel on coherent
  spectator pairs and arbitrary mixtures of prior histories, including straddled and
  final partial windows. The outer-loop bounds and source requirements establish that
  these windows visit every exponent bit exactly once, in chronological order.
  Separately, the mathematical adaptive kernel equals the inverse-Fourier coefficient
  with the same input and outcome order; this uses the existing phase algebra.
  The actual reload-multiply-readout body also has a composed channel, retaining
  coherent branches and all readout outcomes while forgetting only arithmetic
  records. Its source lowering and all 18 multiplication arguments are pinned.
  The clear-wire, admission, history and freshness conditions remain explicit
  inputs to this cycle theorem and still need an induction over every iteration.

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
Its current validation outcome is recorded in
[the resource report](../Resource/Reports/Validation.md).

The remaining work is to instantiate the arithmetic conditions at the single-piece paper
parameters, prove the outer induction for the recycled five-qubit-window schedule using
the checked source-cycle channel, and connect the recorded marginal
to the intended factoring event. Source table contents are identified, including the
parsed nonnegative offset-exponent guard. Concrete input conditions still need
instantiation, and the good-index word transition has not yet been composed with
the full coherent channel and its bad-index approximation bound. The source also carries
the canonical inverse bound; an inverse congruence alone would not imply it.

This checkpoint is not a complete logical-algorithm correctness proof. The unprovided
Appendix F Rust/QIR trace also prevents a trace-equality claim. Neither a successful parse
nor a generated stage discharges these remaining obligations.
