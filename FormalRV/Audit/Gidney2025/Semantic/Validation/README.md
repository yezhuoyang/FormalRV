# Gidney2025: Validation

[Back to semantic index](../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareLookup4Regression](HoareLookup4Regression.lean)
- [ReadoutContractRegression](ReadoutContractRegression.lean)
- [VentContractRegression](VentContractRegression.lean)
- [PaperPointTables](PaperPointTables.lean)
  - The RSA-2048 paper point's context `pctx`: the parameters of `instance/point.json` and the arrays.
    - `Pmod`, `Gpr`, `DLG` and `DLH` are the certified residue primes, their primitive roots and the
      discrete logarithms of `FormalRV/Shor/Witness/RSA2048Residue`.
    - `Tanf` and `Tbar` are lookup tables built for this point.
  - `leaf57_holds` and `leaf58_holds`: the two lookup-table laws, for every prime index, with no
    enumeration.
- [PaperPointRequires](PaperPointRequires.lean)
  - `paper_point_satisfies_parsed_requires`: all 60 conjuncts of the parsed `gidney2025` `requires`
    hold at the paper point (fuel `F + 44000`).
  - `paper_point_tables : TR.At pctx`.
  - `modN_value` (the certified `RSA2048.N`), `ehLogD_value` (Ekerå's offset logarithm `RSA2048.ehD`)
    and `baseH_value`.
- [PaperPointEndToEnd](PaperPointEndToEnd.lean)
  - `paper_point_meets_spec_e2e`: `artifact_meets_spec_e2e` at the paper point.
  - `paper_point_meets_printed_spec`: the printed `spec program:` row at the paper point. Its context
    adds the certified per-depth synthesis tables (`synthEps`, `synthBits`, `tSynth`) that the
    printed `E` reads.
  - The remaining hypotheses are the paper's Assumption 2 (`Assumption2Gap`, `δ ≤ 1/4`, an explicit
    gap) and the machine layout.
