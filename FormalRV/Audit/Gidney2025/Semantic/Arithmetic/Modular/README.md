# Gidney2025 · Modular arithmetic and comparison

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Connect subtraction, borrow flags, conditional add-back and comparison to coherent source assertions. Record branches and retained spectator state are part of the contract.

**Example.** Modulo 7, 2−5 first borrows; adding 7 back gives 4. Clearing the borrow without leaving an input-dependent phase is a separate quantum obligation.

<details open>
<summary>Subfolders</summary>

- [Compare](Compare/README.md) (10): comparator
- [ModAddSub](ModAddSub/README.md) (5): subtraction stage
- [AddBack](AddBack/README.md) (10): add-back command
- [AddBackConditional](AddBackConditional/README.md) (18): add-back conditional row

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
