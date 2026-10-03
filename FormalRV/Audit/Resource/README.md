# Shared resource audits

[Audit index](../README.md)

- [Paper inputs](PaperInputs/README.md): source-backed architecture profiles, actual-code QEC components, machine inputs and independent VM results.
- [Current resource status](PaperInputs/OCAML_RESOURCE_STATUS.md): completed component audits and full-program limitations.
- [Reports](Reports): earlier ledgers, cleanup records and the layout migration map.

Paper-specific logical and physical proof modules live in the corresponding
paper's `Resource` directory. In particular, the Surface-25 Lean component proofs
were in `Gidney2025/Resource/System/Surface25`, retired to `archive/Gidney2025_Surface25` on 2026-10-03.
Shared physical inputs stay together so audit scripts can reuse their machines
and components without duplicating them across papers.
