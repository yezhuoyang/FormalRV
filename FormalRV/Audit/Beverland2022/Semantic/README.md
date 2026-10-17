# Semantic audit

[Bindings/Source.lean](Bindings/Source.lean) parses the authored source and states
definition-equality bindings to the existing GE2021 multiplication, Cuccaro-adder, and
coset-preparation gadget bodies. A separate presence fact ensures that all three
named bodies exist in the parsed source. These equalities identify reused implementations; they
do not themselves import or discharge every precondition of the existing semantic rows.

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
Its current validation outcome is recorded in
[the resource report](../Resource/Reports/Validation.md).

The remaining semantic work is to instantiate the reused arithmetic contracts at the
single-piece parameters, prove separation and record bounds, compose the recycled
five-qubit-window schedule and adaptive readout, and connect its exponent-record marginal
to the intended factoring success event. Table correctness, inverses, zero-state
initialization, approximation/error allocation, and input-size constraints need explicit
instantiation. The unprovided Appendix F Rust/QIR trace prevents a trace-equality claim.

The three source-definition equalities are narrower than an end-to-end correctness
theorem. Neither a successful parse nor a generated stage discharges these obligations.
