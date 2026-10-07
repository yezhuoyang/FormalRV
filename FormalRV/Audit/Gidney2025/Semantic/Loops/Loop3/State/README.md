# Gidney2025 · Loop3: state

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the table-driven modular residue computation.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (19)</summary>

- [HoareLoop3Arithmetic](HoareLoop3Arithmetic.lean)
- [HoareLoop3CoherentArithmetic](HoareLoop3CoherentArithmetic.lean)
- [HoareLoop3CopyState](HoareLoop3CopyState.lean)
- [HoareLoop3InitState](HoareLoop3InitState.lean)
- [HoareLoop3InitValue](HoareLoop3InitValue.lean)
- [HoareLoop3InnerState](HoareLoop3InnerState.lean)
- [HoareLoop3Input](HoareLoop3Input.lean)
- [HoareLoop3LookupArithmetic](HoareLoop3LookupArithmetic.lean)
- [HoareLoop3ModularValue](HoareLoop3ModularValue.lean)
- [HoareLoop3Output](HoareLoop3Output.lean)
- [HoareLoop3Power](HoareLoop3Power.lean)
- [HoareLoop3RoundState](HoareLoop3RoundState.lean)
- [HoareLoop3State](HoareLoop3State.lean)
- [HoareLoop3StateCore](HoareLoop3StateCore.lean)
- [HoareLoop3StepValue](HoareLoop3StepValue.lean)
- [HoareLoop3TableAgreement](HoareLoop3TableAgreement.lean)
- [HoareLoop3TableMeaning](HoareLoop3TableMeaning.lean)
- [HoareLoop3ValueArithmetic](HoareLoop3ValueArithmetic.lean)
- [HoareLoop3Values](HoareLoop3Values.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
