# Inputs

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

[paper_ns_e4.machine](paper_ns_e4.machine) is a deliberately incomplete declaration in the
existing machine syntax. Its qubit capacity is the paper's rounded 8.72M, its factory count
and timing are from Appendix F/Table 7, and physical gate/measurement times are from
Appendix A. It omits services the publication does not fix. Production lowering must refuse
it until those services are explicitly supplied. In particular, omitted fields are not zero,
infinite capacity, or defaults borrowed from GE2021.

The authored source fixes the disclosed input size, generator and two five-bit windows. Its
coset padding and exponent lengths remain parameters. There is no guessed `execution.inputs`
claiming to instantiate the original Rust trace.

[PSSPC](PSSPC/README.md) contains compiler-generated stages of this same source
after external T synthesis and compile-time Clifford-frame transport. It retains
unresolved operations explicitly and records the remaining PSSPC, QEC, and machine
obligations; it is not a replacement for the published fast-block implementation.
