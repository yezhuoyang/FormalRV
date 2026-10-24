# Gidney2025Fixed · Semantic proofs

[Back to the study](../README.md)

Build them with `lake build FormalRV.Targets.Gidney2025Fixed`. The construction reuses
Gidney2025's proofs: the program text is Gidney2025's, so every theorem about the parsed artifact
holds for it. What is new is the event a run is judged by, the parameter point and its witness, and
the rates.

## Compilation

- [`ArtifactIsG25`](Compilation/ArtifactIsG25.lean): the parsed `Gidney2025Fixed.prog` and
  `Gidney2025Fixed.qppm` (gadgets, program, printed row and its definitions, noise block) are
  Gidney2025's, by `rfl` on the files; with it Gidney2025's `artifact_is_the_compilation`.
- [`StochasticSuccess`](Compilation/StochasticSuccess.lean): the rates (`rate_hot_law`,
  `rate_cold_law`, `rate_L_law`), the System row's locations, `gf_budget` (`Λ ≤ 0.1263`),
  `gf_value`, and **`success_at_point`**: a run recovers with probability at least `0.7817`.

## Validation (the `s = 1` point)

- [`PointTables`](Validation/PointTables.lean): the point's scalars and its tables, an instance of the
  construction every point shares ([`Gidney2025/Semantic/Validation/PointContext`](../../Gidney2025/Semantic/Validation/PointContext.lean),
  also the paper point's), built from the
  witness `FormalRV/Shor/Witness/RSA2048ResidueS1` (50,057 primes with Lucas certificates, the
  discrete logarithms of every window product, the window products' coprimality with the prime
  product, `∏ p ≥ N^506` and `2^35·|∏ p bmod N| < N`).
- [`PointTableLaws`](Validation/PointTableLaws.lean): the table laws the `requires` states
  (loops 1, 3 and 4, the transposed bit tables) at the point.
- [`PointRequires`](Validation/PointRequires.lean): `point_satisfies_parsed_requires`, every
  conjunct of the parsed top `requires`, the CRT law among them (`point_crtUnits`).
- [`PointSuccess`](Validation/PointSuccess.lean): the recoverable margin `b = 0.887`
  (`rec_margin_point`), the recoverable mass under Assumption 2 (`point_rec_mass`), and
  `point_success_fault`: every realisation of the artifact with faults of budget `Λ` recovers with
  probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`.

## Shared modules this study added to Gidney2025's proofs

Gidney2025's success chain was written for its useful-pair event. It is now generic in the event
(the useful-pair theorems are its instances, unchanged in statement):

- `Shor/EkeraHastad/Normalization`: the Ekerå–Håstad distribution sums to one, and the recoverable
  set has mass at least `1 − ehTail` (`recoverable_mass_ge`).
- `Gidney2025/Semantic/Composition`: `TopWordMass` (`progMassOn`), `TopAssumption2`
  (`Assumption2On`, `ReadoutGapOn`, `sqrt_progMassOn_ge_of_assumption2On`), `TopReadoutGap`
  (`readoutGapOn_of_top`), `TopRecover` (`recEv`, `RecMargin`, `progMassOn_recEv_ge`),
  `TopRecoverRow` (the row whose outcome is the recoverable test).
- `Gidney2025/Semantic/Compilation`: `TopSemantic`, `ArtifactMeetsSpec(CT)` (forms taking the
  outcome clause as a hypothesis), `RecoverSuccess` (`rec_success_fault`).
