# Shared semantic rules

[Three audits](../README.md)

The shared proof layer lets papers reuse the same contract rules for composition, arithmetic, preparation and measurement.

A useful example is the frame principle: if a command changes register `a` and its proof establishes `P → Q`, a disjoint spectator register must keep its state and correlations. Proving the updated integer value alone is not enough for a quantum program.

| Area | What to inspect |
|---|---|
| [Composition](Shared/Composition) | Hoare composition, specification binding and validation |
| [Arithmetic](Shared/Arithmetic) | Swap and phase-product contracts |
| [Readout](Shared/Readout) | Measurement records, events and probabilities; the semiclassical (recycled) readout |
| [Preparation](Shared/Preparation) | Entry-state boundaries |
| [Lookup](Shared/Lookup) | Unary lookups, measured unlookups and their phase actions |
| [FullState](Shared/FullState) | Word contracts (pair actions, register words, forgetting records), the runway encoding and its register words, prepared amplitudes |

For a concrete example, [the full swap row](Shared/Arithmetic/Swap/HoareSwapFullRow.lean) composes three parsed controlled-X cascades; [its spectator chain](Shared/Arithmetic/Swap/HoareSwapSpectatorChain.lean) tracks the surrounding state.

Paper-specific proofs live in their own Semantic branches: a lemma that reads a paper's program, or that is
stated about one paper's parsed rows, belongs to that paper. Existing declaration namespaces are preserved, so
the full-state contracts that GidneyEkera2021 introduced keep their `GEWordContract`, `GERunway` and
`GEFullStatePilot` names here.
