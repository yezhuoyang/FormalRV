# Frozen inconsistent contract representations

These are actual outputs of the old public `Rules2.compile` API. Its factory record had
independently editable `fields`, `workspace_qubits`, and `declaration` members.

The test parsed the authored `.factory` contract (gate demand 9), retained its admitted
fields, then changed only the cached declaration. `omitted.sysprog` omitted the declaration;
`changed_services.sysprog` printed gate demand 0. Both compiled successfully.

Capture used the old `test/factory_representation.exe --before DIRECTORY`. That mode is
removed: the new abstract factory type cannot express these inconsistent records through
its public API. Do not regenerate these negative controls. `CanonicalContractAudit.lean`
reads the original and emitted fields and checks both discrepancies. Positive canonical
artifacts live in the sibling `CanonicalContracts` directory and are regenerated normally.
