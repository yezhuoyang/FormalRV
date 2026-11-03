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

- [Composition](Composition/README.md): the parsed program's source success (`Program.bv_source_success`): the program lowers to its statements (`Lower.bv_prog_lower`), their rows give their actions, and the final branch family (`Chain.bv_chain`, Zhou2025's `Driver.zh_chain` at one piece) reads a recoverable outcome with probability at least `1 − (√ehTail + √(2K/2^cm))²`. Left: the point's values, layout, arithmetic and tables, and the factoring facts.

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
Its current validation outcome is recorded in
[the resource report](../Resource/Reports/Validation.md).

The outer induction over the windows and the connection to the factoring event are proved
(2 November 2026, `Composition/Program.bv_source_success`): the parsed program lowers to its
statements, the shared window loop leaves the final branch family, and its records read an
outcome recoverable by Ekerå's lattice step; read off the parsed `requires` and evaluated at the
assumed point, with probability at least `0.9958` (`Composition/Point.bv_source_success_at_assumed`).
Its premises are what the `requires` do not carry, the RSA-2048 instance's factorisation `N = p·q`,
its logarithm and the period guard. The source also carries the canonical inverse bound; an inverse
congruence alone would not imply it.

This checkpoint is not a complete logical-algorithm correctness proof. The unprovided
Appendix F Rust/QIR trace also prevents a trace-equality claim. Neither a successful parse
nor a generated stage discharges these remaining obligations.
