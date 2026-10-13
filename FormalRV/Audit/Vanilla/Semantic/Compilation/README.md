# Vanilla: Compilation

[Back to semantic index](../README.md)

These modules tie the logical-measurement stage `Vanilla.qppm` to the source it was compiled from. They
read both files from disk; every equation is checked by the kernel.

**What they prove.** The stage's gadget and program bodies are the rule-based pass chain's compilation of
the source, behind control elimination. Every `spec` row of the stage is the source's row transported with
its own error terms, and the 21 controlled twins that control elimination derives are the only rows left
`unspecified`. The program row is the source row with its outcome bound relaxed by the synthesis budget of
the inverse Fourier transform and by the located logical-error term, and the count functions the stage
prints for that term are the counts of its own gadgets. Under the certified Clifford+T policy, at every
layout and parameter point where the control-eliminated program is admitted, the stage's channel is within
the synthesis budget of that program's channel on every observable of the data.

**What they do not prove.** That a run of the compiled program on a machine with logical errors meets the
row. For the three paper audits that is `artifact_meets_printed_spec`. Here admission of the
control-eliminated program is proved at the unit's witness point only (4 exponent qubits, 3-bit
arithmetic), by evaluation; every other point needs it from gadget contracts. Also open are the step from
the control-eliminated program back to the source as written, for symbolic parameters, and the source row
in the form the endpoint takes.

- [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean)
- [SpecText](SpecText.lean)
- [PrintedRow](PrintedRow.lean)
- [EndpointCT](EndpointCT.lean)
