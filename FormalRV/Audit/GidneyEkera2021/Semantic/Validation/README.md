# GidneyEkera2021: Validation

[Back to semantic index](../README.md)

Validation modules instantiate selected requirements, exercise bindings or record counterexamples. A check at one input point establishes that point; it does not replace the parameterized theorem.

- [ArithmeticContractChecks](ArithmeticContractChecks.lean)
- [MaskedPhaseContractRegression](MaskedPhaseContractRegression.lean)
- [MultiPieceRegression](MultiPieceRegression.lean)
- [PaddingRegression](PaddingRegression.lean)
- [PaperPointRequires](PaperPointRequires.lean): the parsed top `requires` holds at the RSA-2048
  paper point (`bits = 2048`, `gSep = 1024`, `cm = 38`, `ehM = 1023`, `ehL = 1003`, `ehB = 8`), with
  the certified witness of `FormalRV/Shor/Witness` (`requires_holds`)
- [TableContractRegression](TableContractRegression.lean)
