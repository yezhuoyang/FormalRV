# GidneyEkera2021: Contracts

[Back to semantic index](../README.md)

These modules decode the source's `requires` clauses into proof obligations: valid parameters, register layout and the facts needed by calls.

**Example:** a proof conditional on a table identity does not establish that identity for arbitrary external table input; instantiation must supply it.

The geometry of the top-level cleanup (`HoareFinalCleanupRequires`) is in
[SharedGadgets/Semantic/Contracts](../../../SharedGadgets/Semantic/Contracts/README.md).

- [HoareContractChain](HoareContractChain.lean)
