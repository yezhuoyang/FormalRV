# Shared gadgets: what the gadgets mean

[Shared gadgets](../README.md) · [Gidney–Ekerå 2021 semantic proofs](../../GidneyEkera2021/Semantic/README.md)

These modules state facts about the gadgets of [`GE2021.shared.prog`](../GE2021.shared.prog/sources) that read
no program: the models of a gadget's arithmetic, its classical action, the commands its body lowers to and
their coherent action. A paper binds them to its own parse: GidneyEkera2021's Semantic modules show that the
parsed gadgets of `GE2021.prog` lower to these commands and meet their rows, and Gidney2025 and CainXu2026,
whose programs carry the same gadget bodies, use the same commands for their own calls; the facts that
Gidney2025 and CainXu2026 proved about those bodies without reading their programs are here too. No module
here imports a paper folder. The declarations keep the namespaces they were introduced with
(`FormalRV.Audit.GidneyEkera2021.*`, `GEFullStatePilot`, `GEWordContract`, `GERunway`, `CxIQFT`, `GEIQFTBit`,
`FormalRV.Audit.Gidney2025.*`, `FormalRV.Audit.CainXu2026.*`).

## Find a proof by subject

- [Arithmetic/BitWords](Arithmetic/BitWords.lean): bits as numbers, and words as sums of bits
- [Arithmetic/Adders](Arithmetic/Adders/README.md)
- [Arithmetic/Contracts](Arithmetic/Contracts/README.md)
- [Arithmetic/PhaseProducts](Arithmetic/PhaseProducts/README.md)
- [Arithmetic/Swap](Arithmetic/Swap/README.md)
- [Compilation](Compilation/README.md)
- [Compilation/Admission](Compilation/Admission/README.md)
- [Contracts](Contracts/README.md)
- [FullState/Arithmetic](FullState/Arithmetic/README.md)
- [FullState/Core](FullState/Core/README.md)
- [FullState/Lookup](FullState/Lookup/README.md)
- [FullState/ModExp](FullState/ModExp/README.md)
- [FullState/Preparation](FullState/Preparation/README.md)
- [FullState/Readout](FullState/Readout/README.md)
- [FullState/Runway](FullState/Runway/README.md)
- [FullState/Top](FullState/Top/README.md)
- [FullState/Top/Recycled](FullState/Top/Recycled/README.md)
- [Layout](Layout/README.md)
- [Lookup](Lookup/README.md)
- [ModExp](ModExp/README.md)
- [Preparation](Preparation/README.md)
- [Readout/Fourier](Readout/Fourier/README.md)
- [Readout/Outcomes](Readout/Outcomes/README.md)

The cost functions of the same gadgets are in [Resource](../Resource/README.md).
