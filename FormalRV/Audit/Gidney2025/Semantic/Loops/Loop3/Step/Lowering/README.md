# Gidney2025 · Loop3: lowering

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Identify the step's parsed statements with the commands on which the proof runs. This folder concerns the table-driven modular residue computation.

**Example.** `gLoop3Step` parses to eleven statements; `body_lower` proves that they lower to the eleven commands the Hoare proofs compose.

<details>
<summary>Proof modules (19)</summary>

- [HoareLoop3BodyChannel](HoareLoop3BodyChannel.lean)
- [HoareLoop3BodyCoherentUse](HoareLoop3BodyCoherentUse.lean)
- [HoareLoop3BodyCondition](HoareLoop3BodyCondition.lean)
- [HoareLoop3BodyConsume](HoareLoop3BodyConsume.lean)
- [HoareLoop3BodyContexts](HoareLoop3BodyContexts.lean)
- [HoareLoop3BodyDefEnv](HoareLoop3BodyDefEnv.lean)
- [HoareLoop3BodyDelta](HoareLoop3BodyDelta.lean)
- [HoareLoop3BodyFamily](HoareLoop3BodyFamily.lean)
- [HoareLoop3BodyFiberUse](HoareLoop3BodyFiberUse.lean)
- [HoareLoop3BodyInstantiatedLeaves](HoareLoop3BodyInstantiatedLeaves.lean)
- [HoareLoop3BodyInstantiatedVent](HoareLoop3BodyInstantiatedVent.lean)
- [HoareLoop3BodyLowering](HoareLoop3BodyLowering.lean)
- [HoareLoop3BodyParameters](HoareLoop3BodyParameters.lean)
- [HoareLoop3BodyPhase](HoareLoop3BodyPhase.lean)
- [HoareLoop3BodyPhysical](HoareLoop3BodyPhysical.lean)
- [HoareLoop3BodyPhysicalFamily](HoareLoop3BodyPhysicalFamily.lean)
- [HoareLoop3BodySyntax](HoareLoop3BodySyntax.lean)
- [HoareLoop3BodyValueBridge](HoareLoop3BodyValueBridge.lean)
- [HoareLoop3BodyVentLowering](HoareLoop3BodyVentLowering.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
