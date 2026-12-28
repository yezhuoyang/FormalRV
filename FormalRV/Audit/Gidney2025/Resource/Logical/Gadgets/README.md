# Gidney2025 · Operation counts, gadget by gadget

[Paper audit](../../../README.md) · [resource guide](../../README.md)

Connect the logical resource columns to the actual parsed gadget bodies. Composition adds counts and substitutes each call’s arguments; physical time also needs a schedule and a machine.

**Example.** A loop with k identical calls of cost c has logical cost k·c. This says nothing about whether the calls can overlap in time.

<details>
<summary>Proof modules (12)</summary>

- [Adders](Adders.lean)
- [Adders/AddBackAndStep](Adders/AddBackAndStep.lean)
- [Approx](Approx.lean)
- [Bindings](Bindings.lean)
- [Gradient](Gradient.lean)
- [Leaves](Leaves.lean)
- [Loop3](Loop3.lean)
- [ModAddLeaves](ModAddLeaves.lean)
- [OnePrime](OnePrime.lean)
- [Program](Program.lean)
- [Qft](Qft.lean)
- [Tail](Tail.lean)

</details>

These logical results do not establish physical runtime or qubit capacity. Use the [resource guide](../../README.md) for the checked schedule, machine and limits.
