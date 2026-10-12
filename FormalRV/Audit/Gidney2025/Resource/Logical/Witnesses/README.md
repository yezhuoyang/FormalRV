# Gidney2025 · Nonvacuous resource contracts

[Paper audit](../../../README.md) · [resource guide](../../README.md)

Exhibit admissible parameter and table choices, then evaluate resource columns at those same choices. Small witnesses test satisfiability; the RSA-2048 validation lives in the semantic validation branch.

**Example.** A proof of “requires ⇒ cost bound” is useful only if requires can hold. The witness supplies both the tables and the parameter facts.

The parsed top `requires` has 65 conjuncts (`WitnessPoint.conjunct_count`). The last one, `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1` (the primes are a residue system; finding S12 of the [soundness audit](../../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md)), holds at the witness because the six fixture primes are distinct (`ResourceWitnessConjuncts.adm_crtUnits`).

<details>
<summary>Proof modules (8)</summary>

- [ResourceWitness](ResourceWitness.lean)
- [ResourceWitnessAdmissible](ResourceWitnessAdmissible.lean)
- [ResourceWitnessApprox](ResourceWitnessApprox.lean)
- [ResourceWitnessApproxSum](ResourceWitnessApproxSum.lean)
- [ResourceWitnessConjuncts](ResourceWitnessConjuncts.lean)
- [WitnessPoint](WitnessPoint.lean)
- [WitnessTables](WitnessTables.lean)
- [WitnessTablesAt](WitnessTablesAt.lean)

</details>

These logical results do not establish physical runtime or qubit capacity. Use the [resource guide](../../README.md) for the checked schedule, machine and limits.
