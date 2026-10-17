# Zhou et al. 2025: semantic bindings

[Guide](../README.md) · [Resource findings](../Resource/README.md)

The logical program is GE2021's windowed arithmetic at Table II's parameters with a new driver,
`zhRecycled`, that runs iterative phase estimation in groups of `w_exp` exponent bits (the paper's
Fig. 5(a)). These modules bind the parsed file; they do not prove factoring success.

| Module | Statement |
|---|---|
| [Bindings/Source.lean](Bindings/Source.lean) | `zhGadgets`, `zhProgram` and `zhDefs` are the parse of [Zhou2025.prog](../Zhou2025.prog/sources). The definitions are GE2021's (`zhou_arithmetic_definitions`); the 40 imported gadgets agree with GE2021's recursively (`zhou_arithmetic_environment`), so any body calling only them elaborates identically in both environments (`zhou_arithmetic_elab`). The driver is new (`zhou_driver_is_new`). |

## Reuse and its boundary

Every GE2021 semantic theorem about an imported gadget applies to the same gadget here through
`zhou_arithmetic_elab`. The resource proof uses exactly that route
([ToffoliCount.lean](../Resource/Logical/ToffoliCount.lean)).

GE2021's correctness theorem for runway multiplication on the coset representation
(`FormalRV/Audit/GidneyEkera2021/Semantic/FullState/Runway/RwError.lean`, `ideal_step_good` and
`support_symmDiff`) assumes `hwrap : P = 1 ∨ 2^((P - 1)·G + cm + 1) ≤ N`: the top runway piece holds
at least `cm + 1` bits of the modulus. At Table II's `r_sep = 96`, 2048 = 21·96 + 32, so the top
piece holds 32 bits and `2^2060 > N`; the theorem does not apply. The source's contract therefore
omits that clause rather than stating a precondition that is false at the paper point. Whether the
runway construction is correct with a short top piece, or how the paper handles the remainder, is
an open obligation (resource finding Z4).

Open: the driver's coherent action (the recycled-window composition and the adaptive readout), the
approximation error of the coset/runway arithmetic at Table II's parameters, and factoring success.
