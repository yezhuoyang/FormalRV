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
budget of the control-eliminated program's channel on every observable of the data. Control elimination is
sound against the source as written at every parameter point with at least four exponent qubits: every
execution of the control-eliminated program has an execution of `Shor.prog`, with its `ctrl` nodes, that
is the same channel on every state with the four added wires at zero.

**What they do not prove.** That a run of the compiled program on a machine with logical errors meets the
row. For the three paper audits that is `artifact_meets_printed_spec`. Open here are the source row in the
form the endpoint takes (the row is proved for the prepared input state, the endpoint asks for a contract
on every state meeting the `assumes`), the synthesis budget against the printed `E`, and the assembly with
the located logical error.

**The three added wires.** Control elimination puts the copied control, its scratch and the outer control
on wires `m + 4·bits + 3`, `+ 4` and `+ 5`. The row's `requires` reserves the wires below
`m + 4·bits + 3` only, so admission also needs `3 ≤ m`, which puts the three wires below `rec + m`. The
row's guard gives `4 ≤ m` (`four_le_exponent`). The soundness of control elimination is stated with a
fourth wire, `m + 4·bits + 6`, the scratch of the outer window: no gate names it, but the pass's
conditions ask for it clean, and it is below the first record `rec + m` when `4 ≤ m`.

- [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean)
- [SpecText](SpecText.lean)
- [PrintedRow](PrintedRow.lean)
- [EndpointCT](EndpointCT.lean)
- Admission: [Library](Admission/Library.lean), [Contracts](Admission/Contracts.lean),
  [Gadgets](Admission/Gadgets.lean), [Top](Admission/Top.lean)
- ControlElimination: [SourceWires](ControlElimination/SourceWires.lean),
  [Top](ControlElimination/Top.lean)
