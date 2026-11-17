# IonQ 2026: resources

[Paper guide](../README.md) · [Logical](Logical/README.md) · [Validation](Reports/Validation.md)

**Question.** Does the paper's accounting follow from its stated inputs, and does a program written from its
description cost what it says?

**Answer so far.** The accounting does, with one entry off in its last digit, and with the depth of a
syndrome-extraction cycle given without derivation: the transport rule of the architecture the paper builds
on gives a longer cycle for the factory code than printed. The authored program's Toffoli count is within
1 % of the paper's. The architecture's logical measurement through cat states is in the `.qec` language
since 2026-11-16, and single measurements on the paper's memory code reach a VM verdict
([Validation](Reports/Validation.md)); they are component checks. No encoded stage, listing or VM verdict of
the paper's program exists: its lowering stops at products on three blocks
([design note](../../../../docs/design/CAT_STATE_BLOCKS_PROPOSAL.md), "Not done").

## Toffoli count of the authored program at the paper's parameters

Counted by the source interpreter on `secp256k1` (`compiler/analysis/ionq_source`); every Toffoli of the
program is executed on every branch.

| Component | Toffolis | Calls per point addition |
|---|---:|---:|
| Approximate modular addition | 352 | 3 |
| Approximate modular subtraction | 480 | 4 |
| Approximate modular negation | 95 | 1 |
| Square-subtract | 58,493 | 1 |
| Record of the binary GCD, and its inverse | 150,306 | 2 each |
| Replay (division or multiplication) | 272,252 | 1 each |
| In-place multiplication (record, replay, unrecord) | 572,864 | 2 |
| Point addition without lookups | 1,207,292 | |
| Lookup of `2^16` entries | 65,535 | 3 |
| Phase lookup | 32,767 | 1 |
| Point addition | 1,436,664 | |
| 28 point additions and the first lookup of `2^18` entries | 40,488,735 | |

The paper states "approximately 1.196 × 10⁶" for a point addition without lookups (the largest of 100 runs,
counting executed gates) and 40,420,330 Toffoli injections for the compiled program.

## Findings

See the [paper guide](../README.md#findings). The Lean statements are indexed in [Logical](Logical/README.md).

## What is not checked, and why

- Layers, runtime and footprint of a compiled program: there is no `.qec` or `.sysprog` stage. The paper's
  75,251,329 layers are its own compiled figure, taken as stated in `Logical/PaperModel.lean`.
- The mean duration of three Viterbi measurements run together (5.46218 cycles) is a sum over a
  stopping-time distribution; it recomputes numerically and is not derived in Lean.
- The logical failure probability (26.46 %) and the success probabilities (40.7 %, 63.3 %): their arithmetic
  recomputes numerically from the paper's inputs; no Lean statement yet. The logical error rates of the codes
  are the paper's extrapolations of simulations and are inputs.
- The reservoir sizes rest on Poisson tails; not yet stated in Lean.

## Supporting material

- [Validation](Reports/Validation.md): the commands that were run and what they returned.
- [Inputs](Inputs/README.md): the paper's table of Q66 representatives, transcribed, and the catalog of the
  device's codes with the cat declaration of the memory code.
- Sources of the papers are under `Library/` (not tracked): `2609.05625` (the paper), `2604.19481` (Walking
  Cat architecture), `2606.02235` (Schrottenloher's point addition, with its published code), `2607.16166`
  (logical CliNR), `2510.10967` (the Dialog representation).
