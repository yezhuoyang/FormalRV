# FormalRV/Shor/Resource — resource counts (T / Toffoli / magic / qubits) on the verified Shor circuits

## Purpose

This folder takes **resource counts on the verified Shor arithmetic**: exact magic-state /
T-gate / Toffoli tallies for controlled modular exponentiation, plus the physical-circuit
resource-vector reductions and the full-machine sizing for RSA-2048. It is a **client** of the
top-level `FormalRV/Resource/` counter framework (`comTGateCount`, `comRVec`, `uRVec` over
`BaseCom`), not the framework itself — see the naming note below on this collision. The counts
are taken on the objects proven correct elsewhere (the verified MCP oracle, the measured-QPE
skeleton, the Cain/Xu physical gadgets), never on abstract numerals.

## Canonical entry points

- **Clifford+T magic core (RSA-2048), exact:** `FormalRV.Shor.CliffordTControlledModExp.shor2048_magic`
  and `…shor2048_tcount` in [ShorTCountHeadline.lean](ShorTCountHeadline.lean) — `96·2048³ = 824 633 720 832`
  magic states, `7×` that in T. `…tcount_is_seven_times_magic` ties T to the Toffoli count for any
  valid base; the counted gate `ctrlModExpChain` / `ctrlGate` lives in
  [CliffordTControlledModExp.lean](CliffordTControlledModExp.lean).
- **Single-numeral Toffoli / PPM magic count:** `FormalRV.Shor.ModExpToffoliCount.shor2048Toff_eq`
  in [ModExpToffoliCount.lean](ModExpToffoliCount.lean) — the schoolbook `16n³ = 137 438 953 472`
  upper bound pushed through the proved PPM formula (read its header for the honest VERIFIED /
  SCAFFOLDED tiering vs. GE2021's windowed `2.7·10⁹`).
- **Full-machine sizing:** [ShorFullMachineRequirement.lean](ShorFullMachineRequirement.lean) —
  the "is 9.72 M data qubits enough?" answer (no: + factories + routing ≈ 20 M), with T-factory
  scheduling assumptions made explicit.

Each file's docstring states its own honest scope (`VERIFIED` / `SCAFFOLDED` / `ARITHMETIC-ONLY`);
there is no separate gap-map for this folder — **defer to the per-file headers for status**.
`#verify_clean` gates the kernel-clean Phys* family.

## Map

- **Headline / mod-exp counts:** `ShorTCountHeadline`, `CliffordTControlledModExp` (exact Clifford+T
  control), `ControlledModExpCount` (angle-independent control overhead), `ModExpToffoliCount`.
- **Phys* family** (`FormalRV.Shor.Resource` namespace) — resource-vector / T-count reductions of the
  physical Cain/Xu measured-QPE circuit, layer by layer down to the measured-adder wall:
  `PhysBaseComTCount`, `PhysBaseComResourceVector` (the QPE-skeleton ladder sum), `PhysLeafCounts`,
  `PhysMeasuredAdderCount`, `PhysStageWellTyped`, `PhysBaseMulDecomp` → `PhysMulNDecomp` →
  `PhysLookupDecomp` / `PhysAdderDecomp`.
- **State prep:** `ShorInitPrepTCount` (real prep circuit, faithful T-cost 0).
- **Bounds / mechanism:** `ShorCriticalPathFloor` (critical-path lower-bound tool, applied
  ILLUSTRATIVELY — read its STATUS header; not a verified bound on any real circuit).

## Naming

Load-bearing vocabulary (`Real`, `Faithful`, `Measured`, `Phys`, `Weld`, …) is defined in the
repo-root [GLOSSARY.md](../../../docs/reference/GLOSSARY.md). **Collision warning:** this folder is
`FormalRV/Shor/Resource/` (namespaces `FormalRV.Shor.*` / `FormalRV.Shor.Resource.*`), a *client*;
the shared counter framework it consumes is the distinct top-level `FormalRV/Resource/`
(`FormalRV.Resource.*`, home of `comTGateCount` / `comRVec`). Do not conflate the two.

## Related

- **`../../Resource/`** — the top-level counter framework this folder consumes (`comRVec`, `comTGateCount`, `RVec`).
- **`../`** — the Shor headline layer (the verified circuits these counts are taken on).
- **`../../System/`**, **`../../Resource/PPMCount`** — PPM / lattice-surgery lowering feeding `ShorFullMachineRequirement`.
