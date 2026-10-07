# Gidney2025 · Loop3: lowering

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Identify the parsed candidate statements with the commands on which the proof runs. This folder concerns the table-driven modular residue computation. Here “A2” names the third-step repair candidate; it is not the paper’s Assumption 2. Candidate proofs and installed-source proofs have distinct scopes.

**Example.** A proof about an eleven-statement candidate applies to the installed source only after their bodies and placements have been connected.

<details>
<summary>Proof modules (23)</summary>

- [HoareLoop3A2Channel](HoareLoop3A2Channel.lean)
- [HoareLoop3A2ClosedCells](HoareLoop3A2ClosedCells.lean)
- [HoareLoop3A2CoherentUse](HoareLoop3A2CoherentUse.lean)
- [HoareLoop3A2Condition](HoareLoop3A2Condition.lean)
- [HoareLoop3A2Consume](HoareLoop3A2Consume.lean)
- [HoareLoop3A2Contexts](HoareLoop3A2Contexts.lean)
- [HoareLoop3A2DefEnv](HoareLoop3A2DefEnv.lean)
- [HoareLoop3A2Delta](HoareLoop3A2Delta.lean)
- [HoareLoop3A2Family](HoareLoop3A2Family.lean)
- [HoareLoop3A2FiberUse](HoareLoop3A2FiberUse.lean)
- [HoareLoop3A2InstantiatedLeaves](HoareLoop3A2InstantiatedLeaves.lean)
- [HoareLoop3A2InstantiatedVent](HoareLoop3A2InstantiatedVent.lean)
- [HoareLoop3A2Lowering](HoareLoop3A2Lowering.lean)
- [HoareLoop3A2Parameters](HoareLoop3A2Parameters.lean)
- [HoareLoop3A2ParentIntended](HoareLoop3A2ParentIntended.lean)
- [HoareLoop3A2Phase](HoareLoop3A2Phase.lean)
- [HoareLoop3A2Physical](HoareLoop3A2Physical.lean)
- [HoareLoop3A2PhysicalFamily](HoareLoop3A2PhysicalFamily.lean)
- [HoareLoop3A2Semantic](HoareLoop3A2Semantic.lean)
- [HoareLoop3A2Source](HoareLoop3A2Source.lean)
- [HoareLoop3A2Syntax](HoareLoop3A2Syntax.lean)
- [HoareLoop3A2ValueBridge](HoareLoop3A2ValueBridge.lean)
- [HoareLoop3A2VentLowering](HoareLoop3A2VentLowering.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
