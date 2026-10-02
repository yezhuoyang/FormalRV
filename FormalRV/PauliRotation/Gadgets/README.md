# `FormalRV/PauliRotation/Gadgets` — arithmetic gadgets compiled to Pauli rotations

## Purpose

Each of the repo's arithmetic gadget families (Cuccaro/Gidney adders, modular
adders, modular multiplier, Shor mod-exp chains, QROM lookups, Gidney–Ekerå
windowed arithmetic) is compiled through the verified `PauliRotation` pipeline
(`Compiler/GateBridge.lean`) into a parallelized `±{π, π/2, π/4, π/8}` Pauli-rotation
program. Every gadget gets the same triple: the rotation program `<g>Rot`, a
**symbolic** rotation T-count `<g>Rot_countPi8` (composed from the family's own
anchored `tcount_*` theorem, all sizes/placements), and — via
`SemanticInstances.lean` — an end-to-end semantic-correctness instance at anchored
concrete sizes. This is the entry point from arithmetic circuits into the
surface-code lowering stack.

## Canonical entry points

- **The umbrella:** [../Gadgets.lean](../Gadgets.lean) — imports the eight
  per-family files; header documents the uniform `<g>Rot` / `_countPi8` shape.
- **Semantic correctness capstone:** `FormalRV.PauliRotation` theorems in
  [SemanticInstances.lean](SemanticInstances.lean) (e.g. `cuccaroAddConstRot_applyNat`) —
  each per-gadget instance of `gateRotSchedule_applyNat` (from
  [../Correctness/Assembly.lean](../Correctness/Assembly.lean), the `cuccaroRot_applyNat_4`
  exemplar): the parallelized rotation program denotes the gadget's own
  `Gate.applyNat` semantics up to global phase `gphase`, with `opsOK`/width side
  conditions kernel-checked by `decide`. NB `SemanticInstances.lean` is not imported
  by the `Gadgets.lean` umbrella.
- **T-count exemplar:** `cuccaroRot_countPi8` in [CuccaroAdder.lean](CuccaroAdder.lean)
  (`= 14·bits`).

## Map

- [CuccaroAdder.lean](CuccaroAdder.lean) — Cuccaro–DKM ripple adder + const-arith variants.
- [GidneyAdder.lean](GidneyAdder.lean) — faithful / patched Gidney ripple adders.
- [ModularAdderCuccaro.lean](ModularAdderCuccaro.lean) — **the live** `(x+c) mod N` + controlled form.
- [ModularAdderGidney.lean](ModularAdderGidney.lean) — standalone Gidney mod-add pipeline.
- [ModMult.lean](ModMult.lean) — const multiplier + in-place MCP oracle.
- [ModExp.lean](ModExp.lean) — Shor mod-exp chains (verified-oracle + counting model).
- [UnaryLookup.lean](UnaryLookup.lean) — faithful QROM iteration + Gray-code read.
- [Windowed.lean](Windowed.lean) — windowed mul / mod-N / in-place weld / Gray-code.
- [SemanticInstances.lean](SemanticInstances.lean) — every gadget's `_applyNat` instance.

## Naming & status

Load-bearing vocabulary (Real / Faithful / Measured / Gray-code / QROM, etc.) is in
the repo-root [GLOSSARY.md](../../../docs/reference/GLOSSARY.md). All defs/theorems live in namespace
`FormalRV.PauliRotation`. Per-file headers carry their own HONESTY notes
(e.g. `ModExp.lean`: the mod-exp chains have exact per-term T-counts but the
`a^x mod N` chain-correctness is count-only/scaffolded; `GidneyAdder.lean`: the
cost-only skeleton adders are deliberately not compiled). **The parent
[../README.md](../README.md) owns pipeline status**, including that the `PauliRotation`
folder is sorry-free / axiom-clean (`propext, Classical.choice, Quot.sound`), the
"correctness = optimizer leg vs the dictionary leg" caveat, and the fenced gaps
(symbolic-width `opsOK`, QFT-at-four-angles error calculus, readout absorption).

## Related

- [..](..) — `FormalRV/PauliRotation`: the Pauli-rotation IR, compiler, and PPM lowering.
- [../Compiler](../Compiler) — `GateBridge.lean` (`gateRotSchedule`/`gateRots`), schedulers, `ToPPM/`.
- [../Correctness](../Correctness) — `Assembly.lean` (`gateRotSchedule_applyNat`), the Gate-row proofs.
