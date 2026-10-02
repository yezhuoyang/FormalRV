# `FormalRV/PauliRotation/Compiler` — compiling the Pauli-rotation IR down to PPM

Verified compilers turning the `PauliRotation` IR (`±{π, π/2, π/4, π/8}`
Pauli-product rotations `e^{−iθP}`) into hardware artefacts: a Clifford+T gate
dictionary, an ASAP / hardware-bounded (`≤ K`/layer) scheduler, a certificate-
checking optimizer, and — the terminal stage — the **`ToPPM/` lowering** that
turns each rotation into a Litinski magic-state teleport block (π/8 ↦ |T⟩-block,
π/4 ↦ |Y⟩/S-block, π/2 ↦ frame) as a PPM measurement program. Every stage carries
a semantic-preservation theorem and exact count transfer; this is the layer that
connects the rotation IR to the PPM (Pauli-product-measurement) device model.

## Canonical entry points (read first)

- [`ToPPM/Induction.lean`](ToPPM/Induction.lean) — **the preservation theorem**
  `FormalRV.PauliRotation.lowerFlat_denote`: every rotation program lowers to a
  PPM program that reproduces the rotation layer's own matrix semantics on the
  data on *every* measurement branch, up to the explicit branch scalar and the
  ancilla collapses.
- [`ToPPM/GadgetLowering.lean`](ToPPM/GadgetLowering.lean) — **the gadget capstone**
  `lowerGate_denote` / `lowerShorQPE_denote`: gluing `lowerFlat_denote` to the
  dictionary correctness (`gateRots_denote_applyNat`), so a compiled Gate-IR
  gadget's lowered PPM program implements the gadget's Boolean semantics.
- [`ToPPM/LoweredInstances.lean`](ToPPM/LoweredInstances.lean) — `shor15Lowered`:
  the complete Shor-15 circuit (H-layer, verified modexp oracle, banded IQFT) as
  one branch-exact PPM program.
- [`ToPPM/Lowering.lean`](ToPPM/Lowering.lean) — the lowering itself
  (`lowerRot` / `lowerFlat`, per-branch `progDenote`) and the exact T-count
  transfer `lowerFlat_magicT` (`countMagicT ∘ lower = countPi8L`).

Status/axiom claims are owned one level up: see the parent
[`../README.md`](../README.md) "Status / fenced gaps" (e.g. `GateDictionary.lean`'s
own in-file HONESTY BOUNDARY on the not-yet-landed dictionary matrix-correctness
leg, and the fenced 4096-leaf `CCZBlockBranch.lean`).

## Map

- [`GateDictionary.lean`](GateDictionary.lean) — Clifford+T → rotations (Litinski Table 1; CCZ = seven π/8).
- [`GateBridge.lean`](GateBridge.lean) — `gateRots`: Gate-IR → flat rotation sequence, counts.
- [`Scheduler.lean`](Scheduler.lean) / [`SchedulerK.lean`](SchedulerK.lean) — ASAP + hardware-bounded (`≤ K`/layer) parallelizers.
- [`Optimizer.lean`](Optimizer.lean) — certificate checker: replay untrusted `RuleApp` traces, prove exact preservation.
- [`Rules.lean`](Rules.lean) / [`PushRules.lean`](PushRules.lean) — adjacent rewrite + verified Clifford pushing.
- [`CircuitCompile.lean`](CircuitCompile.lean) / [`QFTLadder.lean`](QFTLadder.lean) — circuit-level compile; banded IQFT/QPE rotation programs.
- [`ToPPM/`](ToPPM) — the lowering to PPM: block identities
  ([`TBlock.lean`](ToPPM/TBlock.lean), [`TBlockNeg.lean`](ToPPM/TBlockNeg.lean),
  [`SBlock.lean`](ToPPM/SBlock.lean)), the ancilla-split calculus
  ([`TensorHigh.lean`](ToPPM/TensorHigh.lean), [`Embed.lean`](ToPPM/Embed.lean),
  [`BlockIdentities.lean`](ToPPM/BlockIdentities.lean)), and the 1-CCZ route
  ([`CCZBlock.lean`](ToPPM/CCZBlock.lean), [`CCZLane.lean`](ToPPM/CCZLane.lean) —
  `cczBlock` + `ccz_route_tradeoff`, the 8T-vs-1CCZ economics).

## Naming

All declarations live in namespace `FormalRV.PauliRotation`. Load-bearing tokens
(`Ideal`/`Weld`/`Rev`/`PPM`, etc.) are defined in the repo-root
[`GLOSSARY.md`](../../../docs/reference/GLOSSARY.md). Folder-local reading of the parent
[`../README.md`](../README.md) gives the full `Gate-IR → rotations → schedule →
PPM` pipeline; there is no `Compiler.lean` aggregator — importers pull individual
modules (e.g. `Optimizer.lean` re-exports the scheduler chain).

## Related

- [`..`](..) — the `PauliRotation` IR, semantics, correctness proofs, and gadget compilations.
- [`../../PPM`](../../PPM) — the PPM measurement-program layer this compiler targets.
- [`../Correctness`](../Correctness) — the dictionary/row proofs (`gateRots_denote_applyNat`) the gadget capstone consumes.
