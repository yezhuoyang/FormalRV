# CainXu2026: Arithmetic/Adders

[Back to semantic index](../../README.md)

These lemmas connect gate-level carry operations to addition on the encoded words. A clean carry/work band is part of the contract, so later additions can reuse it.

**Reading example:** an n-bit adder should send `(a, b, 0)` to `(a, a+b mod 2^n, 0)`; returning the work band to zero is as important as the sum.

- [Cuccaro](Cuccaro.lean)
- [RelocAdder](RelocAdder.lean)
- [RelocMajRow](RelocMajRow.lean)
- [RelocUmaRow](RelocUmaRow.lean)
- [RelocWords](RelocWords.lean)
