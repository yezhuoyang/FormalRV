# Vanilla: Compilation

[Back to semantic index](../README.md)

These modules tie the logical-measurement stage `Vanilla.qppm` to the source it was compiled from. They
read both files from disk; every equation is checked by the kernel.

**What they prove.** The stage's gadget and program bodies are the rule-based pass chain's compilation of
the source, behind control elimination. Every `spec` row of the stage is the source's row transported with
its own error terms, and the 21 controlled twins that control elimination derives are the only rows left
`unspecified`. The program row is the source row with its outcome bound relaxed by the synthesis budget of
the inverse Fourier transform and by the located logical-error term, and the count functions the stage
prints for that term are the counts of its own gadgets. The control-eliminated program is admitted at every
parameter point with at least three exponent qubits and the row's `m + 4·bits + 3 ≤ rec`: each of the 25
gadgets it reaches meets an admission contract, 21 of them controlled twins, whose control and scratch
wires lie outside the block of wires their source gadget works on. So, under the certified Clifford+T
policy, at every such point and every layout the data fit, the stage's channel is within the synthesis
budget of the control-eliminated program's channel on every observable of the data.

**What they do not prove.** That a run of the compiled program on a machine with logical errors meets the
row. For the three paper audits that is `artifact_meets_printed_spec`. Open here are the step from the
control-eliminated program back to the source as written, for symbolic parameters, and the source row in
the form the endpoint takes.

**The three added wires.** Control elimination puts the copied control, its scratch and the outer control
on wires `m + 4·bits + 3`, `+ 4` and `+ 5`. The row's `requires` reserves the wires below
`m + 4·bits + 3` only, so admission also needs `3 ≤ m`, which puts the three wires below `rec + m`. The
row's guard gives `4 ≤ m` (`four_le_exponent`).

- [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean)
- [SpecText](SpecText.lean)
- [PrintedRow](PrintedRow.lean)
- [EndpointCT](EndpointCT.lean)
- Admission: [Library](Admission/Library.lean), [Contracts](Admission/Contracts.lean),
  [Gadgets](Admission/Gadgets.lean), [Top](Admission/Top.lean)
