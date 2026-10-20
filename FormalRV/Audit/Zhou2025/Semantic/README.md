# Zhou et al. 2025: semantic bindings

[Guide](../README.md) · [Resource findings](../Resource/README.md)

The logical program is GE2021's windowed arithmetic at Table II's parameters with a new driver,
`zhRecycled`, that runs iterative phase estimation in groups of `w_exp` exponent bits (the paper's
Fig. 5(a)). These modules bind the parsed file and carry the source row to the logical stage's
printed success probability; the source row itself, the driver's coherent action, is open.

| Module | Statement |
|---|---|
| [Bindings/Source.lean](Bindings/Source.lean) | `zhGadgets`, `zhProgram`, `zhDefs` and the top row `zhTop` are the parse of [Zhou2025.prog](../Zhou2025.prog/sources). The definitions are GE2021's (`zhou_arithmetic_definitions`); the 40 imported gadgets agree with GE2021's recursively (`zhou_arithmetic_environment`), so any body calling only them elaborates identically in both environments (`zhou_arithmetic_elab`). The driver is new (`zhou_driver_is_new`). |
| [Compilation/](Compilation/README.md) | `Zhou2025.qppm` is the pass chain's compilation of the source (no window rule), admitted at every point of the row's layout (GE2021's contracts carried over, the driver's proved), and meets its printed row given the source contract: `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB} − E − L`, and `≥ exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)` under stochastic faults. At Table II with `ehB = 7`, `E ≤ 10⁻⁴` and the listing of record's `Λ ≤ 3.48` at the paper's rates, recovery has probability at least 0.0304 per run (`success_at_point`). |

## Reuse and its boundary

Every GE2021 semantic theorem about an imported gadget applies to the same gadget here through
`zhou_arithmetic_elab`. The resource proof uses exactly that route
([ToffoliCount.lean](../Resource/Logical/ToffoliCount.lean)).

GE2021's correctness theorem for runway multiplication on the coset representation
(`FormalRV/Audit/GidneyEkera2021/Semantic/FullState/Runway/RwError.lean`, `ideal_step_good` and
`support_symmDiff`) assumed `hwrap : P = 1 ∨ 2^((P - 1)·G + cm + 1) ≤ N`: the top runway piece holds
at least `cm + 1` bits of the modulus. At Table II's `r_sep = 96`, 2048 = 21·96 + 32, so the top
piece holds 32 bits and `2^2060 > N`. The premise is what makes a coset encoding decode exactly:
the runway digits' weight, below `2^((P - 1)·G + cm + 1)`, must not exceed the encoded value
`s + j·N`. With a short top piece it suffices that the coset index `j` is at least a floor `J0` with
`2^((P - 1)·G + cm + 1) ≤ J0·N`. The runway theorems are now proved for every such floor
(`dec_cosetJ`, `mult_cosetJ`, `count_badJ`, `support_symmDiffJ`, `rw_vector_errorJ`,
`rw_pure_selected_ge_recoverableJ`; GE2021's are the instances at `J0 = 1`): the `J0` low coset
indices count as bad, so the padding guard reads
`4^(ehB + 1)·(2·numMults·(pieceCount·numWinMul + J0 + 1)) ≤ 2^cm`. At Table II `J0 ≤ 2^13`
(`N ≥ 2^2047`), and the guard holds up to `ehB = 7`: the short top piece costs one bit of the
deviation bound. The source's contract states this form, with
`J0 = ceilDiv(2^((pieceCount - 1)·gSep + cm + 1), N)`.

## Open

The source contract (`Compilation.SourceContract`): the driver's coherent action, that is, the
recycled-window composition of the runway multiplications with the adaptive readout, and with it
the outcome clause `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}` of `zhou2025`. Every printed
success theorem in [Compilation](Compilation/README.md) takes it as a premise. Also open is a
parameter point at which the parsed `requires` holds (the RSA-2048 witness with Zhou's layout and
tables), which would make the Table II theorem non-vacuous as GE2021's
`PaperPointRequires.requires_holds` does there.
