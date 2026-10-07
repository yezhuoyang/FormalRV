# CainXu2026: Validation

[Back to semantic index](../README.md)

Validation modules instantiate selected requirements, exercise bindings or record counterexamples. A check at one input point establishes that point; it does not replace the parameterized theorem.

- [PaperPointRequires](PaperPointRequires.lean): the parsed top `requires` holds at the RSA-2048
  paper point, so `CxTop.cx_top_semantic` is not vacuous there (`requires_holds`,
  `top_requires_holds`). The point is:
  - `bits = gSep = pieceLen = 2086` (forced by `N·2^38 ≤ 2^bits`), `cm = 38`, `wExp = wMul = 5`,
    `W = 2048`.
    The paper states no padding; its RSA-2048 run reuses GE2021's circuit, whose padding is 38;
  - `numMults = 606`, `numWinMul = 418`;
  - `ehM = 1023`, `ehL = 1003`, `ehB = 8`.

  The witness is the certified one in `FormalRV/Shor/Witness`, and the encoder is
  [`RequiresExact.cx_requires_of_req`](../FullState/Top/RequiresExact.lean). At this point the exact
  part of the printed success bound is at least `0.99` (`success_bound_at_point`).
