# Gidney2025 rows restated on their own row constants; binding inventory widened (2026-09-12)

**What is new.** Nothing is newly proved. Two existing Gidney2025 modules prove rows through a
wrapper definition: `HoareConstAddSource.block`/`parsed` are stated on `row masked` (with
`row masked := if masked then maskedRow else constRow`), and `HoareReverseSource.block`/`parsed`
on `row k` (`k : ReverseCell`). Both reduce definitionally to the bound row constants, but a
statement-level census, and any consumer that names the row constant, cannot see through the
wrapper. `Gidney2025/HoareWrappedRows` restates them on the constants:

- `const_block`, `const_parsed` (`addConstNoCarry`, `constRow`) and `masked_block`,
  `masked_parsed` (`conditionalAddPNC`, `maskedRow`) are `HoareConstAddSource.block/parsed` at
  `masked := false/true`;
- `first_parsed`, `interior_parsed`, `last_parsed` (`gidneyMeasFirstRev`,
  `gidneyMeasInteriorRev`, `gidneyMeasLastRev`) are `HoareReverseSource.parsed` at
  `.first/.interior/.last`, with the parsed call and its elaboration depth written out.

Each is closed by the existing proof term; the chain gates check that the wrapped proofs (and,
through them, `HoareConstAddChain.sequence`, `HoarePrepContracts.const_block`/`masked_block`,
`HoareAddNoCarry.block`, `HoareReverseSource.lower_mixture`) are what is cited.

**Inventory repair.** `tmp/inventory_bindings.py` only recognised `qparmspec_def X from "path"`
on one line. Gidney2025's `TransplantedLeafSpecs` and `HoarePowerProductRelease` bind their rows
with the path on the next line, so the census reported `powerProduct`, `maskedPhaseFlips` and
`powerProductRelease` as unbound and unimplemented although `Audit.HoarePowerProductContracts`,
`Audit.HoareMaskedPhaseContracts` and `Gidney2025.HoarePowerProductRelease` prove them. The
regex now accepts both forms (481 bindings, up from 427).

`Audit.Hoare` passes **4651 jobs**, exit 0, with **1226 frozen inputs** and exact import
closure matching. The module added here passes 8 clean-proof checks and 7 dependency
gates. Evidence: `tmp/gwr-rows-validation.json`, `tmp/gwr-rows-inputs.json`,
`tmp/gwr-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`).

## Two existing lowering-based rows registered

`Semantic/Unloop2StepRow` (`gUnloop2Step_correct`) and `Semantic/Unloop2RowCorrect`
(`gUnloop2_correct`, `gUnloop2_row_at_the_lowered_call`) existed outside the `Audit.Hoare`
closure; the second could not even be loaded against the current tree until its stale
dependencies were rebuilt. Both are now imported by the aggregate, and
`Gidney2025/HoareUnloop2StepCall` binds `gUnloop2Step_correct` to the parsed call through
`Unloop2Row.gUnloop2Step_lower`. Both rows are `specTriple`s whose `requires` is restated in
`Nat` as explicit hypotheses (at `n = m + 2`); they are lowering-based, not derived from the
`conditionalAddPNC`/`addConstNoCarry` rows, and they are recorded as such.

Both registered rows are gate-checked from `HoareUnloop2StepCall` (`#verify_clean` on
`gUnloop2Step_correct` and `gUnloop2_row_at_the_lowered_call`, a chain gate on the latter), since
their own modules carry no gates. The validation script's textual forbidden-word scan now ignores
comments: the registered modules' docstrings name the forbidden tactics in prose, and the actual
guarantee is the `#verify_clean` axiom check.

## Boundary, stated exactly

- Gidney2025 rows still without an implementation theorem: `gApproxModexp`, `gQftMeasure`,
  `tailAfterPrimes`, `gLoop4`, `gUnloop3`, `gLoop4Step`, `gUnloop3Step` (the measuring spine).
  `gUnloop2Step`/`gUnloop2` are implemented only by the lowering-based rows above.
- GE2021 rows still without an implementation theorem: `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`,
  `gMultiplicationRwLoaded`, `unaryQROMSegCoh`; `cosetPrepFromZero` still consumes the
  lowering-based `mulFromLowConst_correct`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
