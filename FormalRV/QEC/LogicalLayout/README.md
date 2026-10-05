# FormalRV/QEC/LogicalLayout — logical-op → surface-code patch/tile layout, routing & compile

Maps a logical PPM (Pauli-product-measurement) program onto a concrete 2D surface-code
layout and drives it end to end: schedule the gadgets into time layers, route each joint
measurement as a long-range lattice-surgery merge, track the evolving stabilizer frame,
weld the per-gadget diagrams into one, certify the whole thing with `chainOK`/`LaSCorrectFull`,
and (below the logical layer) emit the full physical syndrome-extraction circuit as a Stim
program with independent gate counters. This is the layer that turns the layout-agnostic
lattice-surgery calculus into a *placed*, resource-counted computation.

## Canonical entry points (read first)

- `FormalRV.QEC.Threader.block_correct` — [Compiler.lean](Compiler.lean) §6: a real block
  (`Z̄₀Z̄₂ ; Z̄₂Z̄₄`, two long-range merges, overlapping so the frame evolves) scheduled →
  routed → frame-tracked → emitted → welded, passing the complete `LaSCorrectFull`.
- `FormalRV.QEC.Threader.frameCompile_LaSCorrectFull` — [FrameComplete.lean](FrameComplete.lean) §1:
  the GENERAL driver — any layered schedule whose tracker-emitted (gadgets, surfaces) pass
  `chainOK` + ports compiles to one diagram passing `LaSCorrectFull`.
- `FormalRV.QEC.Threader.every_lego_verified` — [FrameComplete.lean](FrameComplete.lean) §3:
  every `GadgetKind` in the Lego catalog compiles to verified lattice surgery (claimed
  complete for {H,S,CNOT,CZ,CCZ} + M_X/M_Y/M_Z).
- `FormalRV.QEC.LogicalLayout.compilePPM` / `compilePPM_measCount` — [StimDriver.lean](StimDriver.lean):
  the top-level PPM → full `PhysCircuit` → Stim driver, with the measurement count proven
  equal to an independent tree-walk over the generated circuit (not an asserted formula).

Status/axiom-cleanliness: no `#verify_clean` markers in this folder — do not assume kernel
purity per file. The Bridge.lean header attributes the lifting lemma `weldChain_LaSCorrectFull`
as "axiom-clean, no native_decide"; most concrete block/gadget checks discharge by
`native_decide` (the `Lean.ofReduceBool` axiom).

## Map

- [Geometry.lean](Geometry.lean) — 2D `Tile`/`Board`, Manhattan `routePath`, `channelVolume`,
  `placedSurgeryOp`; `placed_conflict_iff_paths_overlap` (surface/routing coupling, `Geometry` ns).
- [Compiler.lean](Compiler.lean) — the integrated compiler: ASAP schedule + long-range merge
  routing + frame weld; the `block_correct` capstone.
- [FrameTracker.lean](FrameTracker.lean) / [FrameComplete.lean](FrameComplete.lean) — evolving
  stabilizer-frame tracker (`evo_correct`) and the general frame-compile driver + Lego completeness.
- [Bridge.lean](Bridge.lean) — scalable per-gadget certificates (`cert_*`) + `weldChain_LaSCorrectFull` lift.
- [Threader.lean](Threader.lean) / [PlacedGadgetRouting.lean](PlacedGadgetRouting.lean) — placement/threading,
  ASAP scheduler, gadget routing, and the hardware-free qubit counts (data area, derived routing
  fabric, CCZ magic count).

> **Layering (2026-07, `scripts/checks/check_layering.py` R1).** This folder is the DEMAND side and no
> longer imports `FormalRV.System.*`. The device-PRICED declarations that used to live in
> `DerivedRoutingBridge.lean`, `PlacedGadgetRouting.lean` and `Threader.lean` §3 — magic-factory
> qubits, the `deviceQubits` total, the reserved factory columns, and the GE2021 `22 071 129`
> endpoint — moved verbatim (same statements, same proofs) to
> [`FormalRV/System/Compose/QECDeviceTotals.lean`](../../System/Compose/QECDeviceTotals.lean).
> The abstract reservation/conflict algebra `Geometry.lean` builds on now lives in
> [`FormalRV/Core/ReservationModel.lean`](../../Core/ReservationModel.lean).
- [StimDriver.lean](StimDriver.lean) / [PhysicalCompile.lean](PhysicalCompile.lean) / [MagicMerge.lean](MagicMerge.lean)
  — PPM → detailed physical circuit + Stim, multi-block merge, useT/useCCZ magic injection.
- [CompileReport.lean](CompileReport.lean) — honest resource counters (tree-walks over the routed structure).
- Support: [FixedBoard.lean](FixedBoard.lean), [GlobalIndex.lean](GlobalIndex.lean), [Labeling.lean](Labeling.lean),
  [Notation.lean](Notation.lean), [DerivedRoutingBridge.lean](DerivedRoutingBridge.lean), [Examples.lean](Examples.lean).

## Naming

Vocabulary (Faithful / Measured / Weld / PPM = Pauli-product measurement, etc.) is in the
repo-root [GLOSSARY.md](../../../docs/reference/GLOSSARY.md). This folder is NOT a single namespace: the
compiler/scheduler/frame files use `FormalRV.QEC.Threader`, geometry uses
`FormalRV.QEC.Geometry`, and the physical/Stim drivers use `FormalRV.QEC.LogicalLayout`.
There is no in-folder aggregator (`FormalRV/QEC/LogicalLayout.lean` does not exist).

## Related

- [../LatticeSurgery/](../LatticeSurgery/README.md) — the merge/split calculus this layer places (`LaSre`, `weldChain`, `LaSCorrectFull`).
- [../Circuit/](../Circuit) — the per-patch syndrome-extraction circuits + independent counters the drivers reuse.
- [../Gidney21/](../Gidney21/README.md) — the Shor arithmetic (adder/modexp) lowered to PPM programs fed through this compiler.
