# Inputs

[PaperPoint.json](PaperPoint.json) pins the gate-based nanosecond, physical-error `10^-4`
RSA-2048 point in Appendix F of [2211.07629v1](https://arxiv.org/html/2211.07629v1).
The original Microsoft sample is pinned by commit and retained in `Library/2211.07629`.
It supplies aggregate counts, not the Rust implementation or its QIR trace.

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
