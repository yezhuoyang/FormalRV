`HoareSuccessRequires.lean` closes the remaining source-to-number-theory input
gap. The top specification already asserts root equations and divisor tests for
its computed `ehFactorLow` and `ehFactorHigh`; previous analytic consumers instead
received prime factors and their relation to N as external hypotheses.

The new owner pins and evaluates those actual source definitions, including
integer square root, subtraction, and division. The source discriminant bound
justifies the natural-number subtraction. The source's lower-factor and ordering
tests establish distinctness and the minimum prime domain. Its two bounded
divisor tests imply `Nat.Prime`, and the two root equations prove both
`N = p*q` and `ehD = p+q`. These conclusions use the selected parsed source
requirement, rather than a separately authored factorization premise.

The numeric `Conditions` bundle also obtains coprimality from the actual modular
inverse, the exponent dimensions and alignment, multiplication-window coverage,
the full finite no-collision guard, and the padding budget. Existing
`HoareIdealOutcome.requires_analytic_domain`,
`HoareReadoutEvent.requires_readout_geometry`, and
`HoareArithmeticBudget.parsed_requires_budget` remain the owners of their
already proved source decoders. The new owner does not duplicate those proofs.

All eight clean gates pass in `success-requires-final.log` (direct Lean exit 0).
No axioms, `sorry`, native computation certificates, new interpreter, source-file
changes, or output-distribution hypotheses were added. The earlier diagnostics
are retained, and the temporary source-AST inspection file has been removed.
The module also built ordinarily with its eight gates in
`source-terminal-event-build.log`; that broader batch reported an unrelated
`HoareSourceTerminal` failure, subsequently repaired by its owner.

`HoareSourceSuccessRequires.parsed_prefix_iqft_from_requires` now passes its
clean gate too (`source-success-requires-final.log`, direct Lean exit 0, no
warnings). It invokes the actual arithmetic-prefix/IQFT probability theorem
using only the actual parsed top requirement, caller/context scalar and array
bindings, and the prefix's actual lowering pin. Its public statement has no
independent factorization, period, layout, prepared-state, table-correctness,
normalization, or probability premise. It selects the source `ehD`, with the
prime-factor sum proved internally. Terminal measurement/event transfer and
the whole-program source endpoint remain owned by the parent task.

The separate `Ctx.recBase` is a runtime/specification binding. It is not the
ordinary source variable named `recBase`, which names a different logical wire
band. This decoder leaves that distinction intact; the terminal composition
must bind physical saved records to `ctrl + 1` explicitly.
