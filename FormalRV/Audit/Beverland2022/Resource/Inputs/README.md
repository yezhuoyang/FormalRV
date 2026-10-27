# Inputs

**Full-stack implementation milestone completion: 62.5% (5/8), as of
26 October 2026.** See the [shared completion rubric and remaining milestones](../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[PaperPoint.json](PaperPoint.json) pins the gate-based nanosecond, physical-error `10^-4`
RSA-2048 point in Appendix F of [2211.07629v1](https://arxiv.org/html/2211.07629v1).
The original Microsoft sample is pinned by commit and retained in `Library/2211.07629`.
It supplies aggregate counts, not the Rust implementation or its QIR trace.

On 17 October 2026, a focused follow-up checked the paper's reference [98] to the
sample directory, including the
[directory manifest](https://raw.githubusercontent.com/microsoft/Quantum/900993366080c015eb24fa84d09c3019f600656c/samples/azure-quantum/resource-estimation/README.md)
and [complete pinned repository tree](https://api.github.com/repos/microsoft/Quantum/git/trees/900993366080c015eb24fa84d09c3019f600656c?recursive=1).
The plausible sibling
[CLI factoring sample](https://raw.githubusercontent.com/microsoft/Quantum/900993366080c015eb24fa84d09c3019f600656c/samples/azure-quantum/resource-estimation/integer-factorization-with-cli/Program.qs)
is a separate Q# example: its entry point uses 31 bits, generator 11 and modulus
`2^31 - 1`, with exact modular arithmetic. The
[QIR notebook](https://raw.githubusercontent.com/microsoft/Quantum/900993366080c015eb24fa84d09c3019f600656c/samples/azure-quantum/resource-estimation/estimation-qir.ipynb)
constructs a controlled-S demonstration. Neither provides the original RSA-2048
Rust/coset implementation or its trace. These inspected sources do not resolve
`cm`, `nA`, `ehL`, the sampled dynamic outcomes, or the missing machine services
listed in `PaperPoint.json`. This finding is limited to the retained paper and
inspected pinned sample tree; it does not assert absence from every public release.

A further check on 18 October 2026 found the later
[QDK factoring sample introduced on 8 February 2024](https://github.com/microsoft/qdk/commit/a9ea0a5d8c07960c977653f9c86c1b225055d837).
For RSA-2048 its formulas give exponent widths 2048/1024 and padding 44. These
are separately attributed choices, not values recovered from the 2022 Rust
implementation. The [same-commit notebook](https://raw.githubusercontent.com/microsoft/qdk/a9ea0a5d8c07960c977653f9c86c1b225055d837/samples/estimation/estimation-factoring.ipynb)
excludes semi-classical Fourier transformation; its Q# source uses
`RepeatEstimates` with `i=0` at both window loops (lines 113–121 and 164–174).
It is not an executed full RSA trace and does not close this audit's inputs.

[paper_ns_e4.machine](paper_ns_e4.machine) is a deliberately incomplete declaration in the
existing machine syntax. Its qubit capacity is the paper's rounded 8.72M, its factory count
and timing are from Appendix F/Table 7, and physical gate/measurement times are from
Appendix A. It omits services the publication does not fix. Production lowering must refuse
it until those services are explicitly supplied. In particular, omitted fields are not zero,
infinite capacity, or defaults borrowed from GE2021.

By user decision of 19 October 2026, values the paper does not fix are now chosen
by us and kept separately in [Assumed](Assumed/README.md): a complete parameter point
(`cm = 44`, `nA = 2048`, `ehL = 1024` from the later QDK sample, derived values, tight
register bases) and a complete machine (the paper's fields plus nine chosen services).
This file and `paper_ns_e4.machine` stay public-only; results at the assumed point are
labeled as such.

The nine omitted mandatory machine fields are recorded explicitly in
`PaperPoint.json`. The existing compiler and VM require concrete machine
quantities: VM `--inputs` does not bind missing machine services. Also,
Appendix C Eq. (5) defines factory output at a 99-percent confidence level,
and omits transfer overhead. The recorded 72,800 ns is a factory round model;
it does not establish a deterministic successful-delivery contract.

The authored source fixes the disclosed input size, generator and two five-bit windows. Its
coset padding and exponent lengths remain parameters. There is no guessed `execution.inputs`
claiming to instantiate the original Rust trace.

[PublicKnown.inputs](PublicKnown.inputs) supplies the disclosed input size,
generator and window sizes, the RSA-2048 challenge modulus, and the generator's
derived modular inverse to the existing QEC requirements checker. The modulus
is transcribed from [RSA Laboratories' archived challenge list](https://web.archive.org/web/20061209135708/http://www.rsasecurity.com/rsalabs/node.asp?id=2093);
the published decimal length and digit sum are recorded in `PaperPoint.json`.
The inverse is computed with Zarith from `g=7` and this modulus, then checked
by the carried modular identity. It is derived input, not an additional
published algorithm parameter.

The checker uses bounded exact integers through the same expression traversal
as the compiler's native-integer evaluator. Expression arithmetic and enumeration
limits produce an undecidable result; oversized input values are rejected before
checking. Neither case truncates a value or accepts an untested requirement.
The requirement parser's native constant folding still refuses literal
`2^2048`; the actual source's parameterized `2^bits` is preserved and evaluates
exactly when `bits=2048`. This remains a partial probe: padding, exponent widths,
derived geometry, lookup tables and machine services are unbound. The
padding-dependent `Ninv` is distinct from `gInv` and remains unbound.

[PSSPC](PSSPC/README.md) contains compiler-generated stages of this same source
after external T synthesis and compile-time Clifford-frame transport. It retains
unresolved operations explicitly and records the remaining PSSPC, QEC, and machine
obligations; it is not a replacement for the published fast-block implementation.
