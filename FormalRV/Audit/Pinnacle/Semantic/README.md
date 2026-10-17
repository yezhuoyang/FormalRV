# Pinnacle: semantic implementation status

[Paper audit index](../../README.md)

No faithful full Pinnacle `.prog` program or Lean program-correctness proof is currently installed in this audit. The present work uses the existing language only. A paper resource formula replay is not a source-program implementation or semantic proof; see the [Resource guide](../Resource/README.md) for its separate scope.

A first runnable component is the [four-lane accumulator reduction regression](../../../Examples/Pinnacle/README.md), deliberately stored outside `Audit`. It checks the need to restore a modified sibling accumulator after its partial sum reaches the root, using the shared modular-adder source and existing compiler. Its ordinary modular representation and unitary adder are component-test choices, not claims that the paper uses that layout or cost. Finite basis-state checks and a wrong-uncompute negative control do not establish the full paper algorithm.

The remaining source work includes the paper's actual approximate-residue representation, prime batching, all four per-prime loops, faithful input-lookup streaming, binary-tree aggregation at general parallelism, Clifford-frame cleaning, complete non-root uncomputation and readout. Each stage also needs contracts and source-level correctness evidence. Pinnacle's qLDPC implementation, factories, routing, decoder timing and full machine contract remain separate downstream obligations. The component supplies none of those results.

The existing Gidney2025 source contains relevant residue-arithmetic work, but importing the whole paper as a library is not a valid shortcut: the current compiler selects the first program entry after `use` expansion. A wrapper around that source could compile Gidney2025's program instead of a Pinnacle entry. Shared extraction or an explicitly approved compiler/language change must precede a faithful reuse path; no such change is introduced here.

An older overview is retained locally as ignored historical material. Its references to modules absent from this checkout are not current proof evidence. Neither that overview nor the presence of this directory establishes completed audit coverage.
