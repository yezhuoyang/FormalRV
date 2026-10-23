# Textbook: Compilation

[Back to semantic index](../README.md)

These modules tie the logical-measurement stage `Textbook.qppm` to the source it was compiled from. They
read both files from disk; every equation is checked by the kernel.

**The result.** `Textbook.qppm` meets its own printed `spec program:` row on a machine with located logical
errors (`artifact_meets_printed_spec`): at every parameter point where `r` is the order of `a` and the
row's `requires` holds, whenever the stage's footprint fits the machine, every located realisation of the
stage satisfies `ensures … within E + 2·L` and finds the order with probability at least
`4 / (π²·K(N)) − E − L`, with `E` the printed synthesis budget of the inverse Fourier transform and
`L = pL·N_L + pT·N_T + pI·N_I` the located logical error (`success_probability_value`).

On a machine without logical errors the stage's own channel finds the order with probability at least
`4 / (π²·K(N)) − rowApproxError m`, a number with no table in it (`ideal_run_success`), and for a modulus
below `2^2048` independent runs need at most 904 shots in expectation
([`expected_shots_of_the_stage`](../../Resource/Logical/ErrorBudget/ShotsOfTheStage.lean)).

**What they prove.** The stage's gadget and program bodies are the rule-based pass chain's compilation of
the source, behind control elimination. Every `spec` row of the stage is the source's row transported with
its own error terms, and the 21 controlled twins that control elimination derives are the only rows left
`unspecified`. The program row is the source row with its outcome bound relaxed by the synthesis budget of
the inverse Fourier transform and by the located logical-error term, and the count functions the stage
prints for that term are the counts of its own gadgets. The control-eliminated program is admitted at every
parameter point with at least three exponent qubits and the row's `m + 4·bits + 3 ≤ rec`: each of the 25
gadgets it reaches meets an admission contract, 21 of them controlled twins, whose control and scratch
wires lie outside the block of wires their source gadget works on. So, under the certified Clifford+T
policy, at every such point, whenever the stage's footprint (data, ancilla sites, records) fits the
machine, the stage's channel is within the synthesis budget of the control-eliminated program's channel
on every observable of the data. Control elimination is sound against the source as written at every
parameter point with at least four exponent qubits, `m + 4·bits + 3 ≤ rec` and `rec + 2·m ≤ dim`: every
execution of the control-eliminated program has an execution of `Shor.prog`, with its `ctrl` nodes, that
is the same channel on every state with the four added wires at zero.

The source row is proved on the prepared input state; the endpoint asks for a contract on every valid
state meeting the `assumes`. The `assumes` names every wire, so such a state is the prepared basis state
(`shAssW_pins`), it is zero on the four added wires, and the control-eliminated program is trace
preserving because it is admitted: `elaborated_semantic` is the source row as a contract of the
control-eliminated program. The certified synthesis budget of the stage is at most
`qftWeight ctDepthEps m` (`program_budget`), which is the row's approximation error `rowApproxError m`
(`qftWeight_eq`) and is at most the printed `E` when the table is at least the certified errors
(`qftBound_ge_weight`). That the printed `E` equals it when the table holds exactly the certified errors
is not proved.

**What the result assumes.** Hypotheses of `artifact_meets_printed_spec` beyond the row's `requires` and
its guard at the order:

- The context binds the program's six parameters and `dim`, and its record base is the row's own `q:`
  width, `rec + m`.
- The context's `synthEps` table is at least the certified error of every depth, and its `synthBits` and
  `tSynth` tables at least the Clifford+T policy's step counts.
- The fuel: `bits + 2` and `2·m + 7` at most the row's fuel, and the program instantiates within it.

Nothing is assumed of `N` beyond the row: the outcome row is taken from the direct proof of the
controlled multiplication, at every modulus (`vanillaShor_outcomes_direct`). The route through the chained
gadget rows needs `N` not a power of two, because the row of `modMulConst` asks every constant
`(a·2^w) mod N` to be positive and its callers' rows do not supply that; `N = 4`, `a = 3` meets the
program's row and not the gadget's.
- The layout: the data `rec + 2·m`, then the stage's ancilla sites and records, below `dim`.
- The noise is the located model of the stage's `noise` block (`LocatedGround`): a positive,
  trace-preserving map within `2·p` of the identity after each measurement and preparation, and at most
  `V` more at idle locations. It may be coherent and correlated in space; it has no memory between
  locations, no leakage and no faulty classical control. The theorem takes the rates and `V` as
  parameters; that the file's noise block names them so is `noise_rates` and `noise_idle`.

**What the result does not cover.** The row's `resource` line; the gadget rows, whose text is the source's
transported (`SpecText`) and of which the 21 controlled twins are `unspecified`; an instance of the
located theorem (the hypotheses it shares with the run without logical error are met at the unit's witness
point, `ideal_run_at_witness`; its table and fuel hypotheses are not instantiated); and the stages below
this one: that the `.qec` stage and the timed listing, with their AutoCCZ factories, are located
realisations of this stage is not a Lean statement.

**The added wires.** Control elimination puts the copied control, its scratch and the outer control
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
- [SourceRow](SourceRow.lean)
- [SynthesisBudget](SynthesisBudget.lean)
- [ArtifactMeetsPrintedSpec](ArtifactMeetsPrintedSpec.lean)
- [IdealRun](IdealRun.lean)
