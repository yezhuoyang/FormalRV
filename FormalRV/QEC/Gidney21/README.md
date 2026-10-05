# FormalRV/QEC/Gidney21 — surface-code (d=27) lattice-surgery lowering of Gidney–Ekerå 2021

The **QEC-layer machine instantiation** of the Gidney–Ekerå "8-hours RSA-2048" paper (arXiv:1905.09749): a
PPM-program → physical lattice-surgery compiler that emits a fully-detailed surface-code circuit at
level-2 distance **d = 27** and proves it semantically correct, then reads every resource number off
the *proven* object. Each `<Gadget>.lean` carries the EXACT PPM object the PauliRotation layer already
verified (`LoweredOK`) through the physical compiler `compileToPhysical` (= `compilePPM @ d=27`) — no new
circuit is invented; the whole pipeline stays one consistent object.

> **Placement / token note.** This is the *same paper* as [`../../Audit/GidneyEkera2021/`](../../Audit/GidneyEkera2021)
> (see the `GE2021 / GidneyEkera2021` row of the repo-root [`GLOSSARY.md`](../../../docs/reference/GLOSSARY.md)); the folder is
> named `Gidney21` and lives under `QEC/`, **not** under `Audit/`, deliberately: the QEC layer's import
> discipline (enforced by `scripts/checks/check_layering.py`, see [`../README.md`](../README.md)) forbids any
> `FormalRV/QEC/` file from importing `FormalRV.Audit.*` / `FormalRV.Shor.*` / `FormalRV.System.*`. QEC
> owns the machine lowering; `Audit/GidneyEkera2021/` owns the paper-claim resource audit.

## Canonical entry points

- **The end-to-end compiler + headline correctness** — [`EndToEnd.lean`](EndToEnd.lean):
  `FormalRV.QEC.Gidney21.compileToQEC` (PPM program → `VerifiedQECProgram`, correctness as a *field*) and
  `FormalRV.QEC.Gidney21.compileToQEC_correct` (for ANY PPM program the compiled d=27 schedule is
  `ScheduleFullyCorrect`). Resource counters (`measurements`, `gates`, `dataQubits`, `syndromeQubits`)
  are defined ON `VerifiedQECProgram`, so they only ever parse a proof-carrying object.
- **The dispatch that discharges it** — [`AdaptiveDispatch.lean`](AdaptiveDispatch.lean):
  `fullSchedule` + `fullSchedule_fully_correct` (every measurement of every statement, adaptive branches
  included, routed by Pauli type to a verified merge).
- **Resource table + paper gap analysis** — [`ResourceTable.lean`](ResourceTable.lean):
  `perPatch_gap` (paper `2(d+1)²=1568` − verified bare-patch `1457` = `111` routing/border qubits).

Proof status is carried in-file (theorem bodies; this folder uses no `#verify_clean` marker). Defer to the
theorem statements above and to [`../README.md`](../README.md) (QEC-layer charter + honest residues) rather
than restating open/closed here.

## Map

- `Compiler/Board.lean`, `Compiler/Lower.lean` — qubit layout + **the compiler** (definitions only, no proofs).
- `Common.lean` — shared recipe re-export; every gadget file imports it.
- `Correctness.lean`, `Resource.lean`, `Accounting.lean` — semantic correctness / walked counts / bookkeeping, split from compilation.
- `SurgerySemantics.lean`, `AlgorithmCorrectness.lean` — per-merge `MergeFullyCorrect`, lifted to whole schedules (CNOT, CCX injection).
- Merge primitives: `RotatedMerge.lean`, `MixedMerge.lean`, `YMerge.lean`, `YFromT.lean`, `YByEdgeTracking.lean`, `SplitDetach.lean`, `RotatedMerge`/`QuadraticFrame`/`BasisFrame`/`ColorEnforcing`.
- Schedule machinery: `GadgetSchedule.lean`, `GadgetScheduleDispatch.lean`, `ScheduleFlowSoundness.lean`, `GadgetToLaS.lean`, `FoldPPMProg{,Scale}.lean`.
- Arithmetic gadgets (each cites its existing `LoweredOK`): `CuccaroAdder.lean`, `ModMult.lean`, `ModExp.lean` (a=7 mod 15), `Windowed.lean` (window-2 table-lookup multiplier).
- `*Demo.lean` (`ModMultDemo`, `CuccaroAdderDemo`, `ShorBlockDemo`) — concrete `#eval` instances.

## Naming

Load-bearing tokens (`Real`, `Faithful`, `Measured`, `Weld`, `Ideal`, `LoweredOK`, `eh*`, `g25`) are defined
in the repo-root [`GLOSSARY.md`](../../../docs/reference/GLOSSARY.md). Folder-specific: everything is in the flat namespace
`FormalRV.QEC.Gidney21`; `*_compiled : GadgetCompiledOK` = a gadget's semantic-correctness headline,
`*_measCount` / `*_qubits` = its resource counts walked from the monolithic physical circuit.

## Related

- [`../../Audit/GidneyEkera2021/`](../../Audit/GidneyEkera2021) — the *same paper's* resource-claim audit (above the QEC layer; cannot be imported here).
- [`../LatticeSurgery/`](../LatticeSurgery) — the merge/readout/surgery primitives this compiler targets.
- [`../README.md`](../README.md), [`../Codes/`](../Codes) — the QEC-layer charter and the surface/HGP/BB/LP code corpus.
