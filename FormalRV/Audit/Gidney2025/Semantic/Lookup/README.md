# Gidney2025: Lookup

<!-- gidney-addback-mixed-20260926 -->
September 26: the checked add-back extension handles mixed readout labels,
reusing shared polarization, mixture and label-admission proofs. The actual
lookup/subtraction/readout/add-back sequence is composed, including both record sums.
Enclosing parent input admission and the whole reverse-step assertion remain open.
Validation: aggregate build, source bindings and fresh census passed. No new whole specification is counted.
<!-- /gidney-addback-mixed-20260926 -->

<!-- gidney-mixed-input-20260925 -->
September 26: the actual two copies, lookup, subtraction and first readout
compose through parsed assertions on the mixed state. Seven new helpers
reuse existing Hoare rules; three proofs were generalized in place. Four
additional lookup-locality bypass/dependent declarations were removed.
Parent admission and the final >=1/8 outcome remain open.
Validation: aggregate source validation and fresh implementation census passed. See the current gap map for scope.
<!-- /gidney-mixed-input-20260925 -->

[Back to semantic index](../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareAnfLookupPrefix](HoareAnfLookupPrefix.lean)
- [HoareLookupCells](HoareLookupCells.lean)
- [HoareLookupCoherent](HoareLookupCoherent.lean)
- [HoareLookupCoherentUse](HoareLookupCoherentUse.lean)
- [HoareLookupConsume](HoareLookupConsume.lean)
- [HoareLookupContract](HoareLookupContract.lean)
- [HoareLookupInput](HoareLookupInput.lean)
- [HoareLookupRow](HoareLookupRow.lean)
- [HoareLookupWriters](HoareLookupWriters.lean)
- [LookupPPRow](LookupPPRow.lean)
- [LookupPPValue](LookupPPValue.lean)
- [LookupTableCircuit](LookupTableCircuit.lean)
- [LookupTableLoop](LookupTableLoop.lean)
- [LookupTableSyntax](LookupTableSyntax.lean)
