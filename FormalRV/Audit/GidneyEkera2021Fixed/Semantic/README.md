# GidneyEkera2021Fixed: semantic proofs

[Guide](../README.md) · [Resource findings](../Resource/README.md) · [GE2021's proofs](../../GidneyEkera2021/Semantic/README.md)

GidneyEkera2021Fixed proves nothing about GE2021's program anew; it shows its files are GE2021's and evaluates
GE2021's theorems at its own point. Build: `lake build FormalRV.Targets.GidneyEkera2021Fixed`.

| Module | What it proves |
|---|---|
| [`Compilation/ArtifactIsGE.lean`](Compilation/ArtifactIsGE.lean) | The parses of `GE2021Fixed.prog` (gadgets, program) and of `GE2021Fixed.qppm` (artifact, printed `program` row and its definitions, `noise` block) are GE2021's, by `rfl`: the `code surface d=31` header is the only difference in the files, and the logical readers do not keep it. Hence `artifact_is_the_compilation`: `GE2021Fixed.qppm` is the verified pass chain's compilation of `GE2021Fixed.prog` (`compileKW false .autoOpen`), and every GE2021 theorem about `geArtifact`, `geRow`, `geNoise` is about GidneyEkera2021Fixed's files. |
| [`Validation/PointRequires.lean`](Validation/PointRequires.lean) | GE2021's parsed top `requires` holds at the GidneyEkera2021Fixed point (`requires_at_point`) with the numbers of `Resource/Inputs/GE2021Fixed.inputs`, one for one: `wExp = wMul = 3`, `gSep = 256` (eight pieces), `cm = 44`, the register bases the VM reads, the certified RSA-2048-shaped witness. The kernel decides the arithmetic clauses at the list (`point_checks`), and the shared [`GidneyEkera2021/Semantic/Validation/PointWitness.lean`](../../GidneyEkera2021/Semantic/Validation/PointWitness.lean) gives the rest at any list that checks (`requires_holds_of`, `layout_of`). The exact part of the success bound at these Ekerå–Håstad numbers is GE2021's `success_bound_at_point`. |
| [`Compilation/StochasticSuccess.lean`](Compilation/StochasticSuccess.lean) | The rates are GE2021's laws at `d = 31` (`rate_block_law`, `rate_L_law`, `factory_law`: the two-level factory at `(17, 31)` is at most `1.02·10⁻¹²`). The printed synthesis budget at the point is at most `3029·3·(29·10⁻⁹ + 2⁻²⁸)` (`printed_budget_at_point`), the noiseless part at least `0.9916` (`noiseless_at_point`), and the System row's locations give `Λ ≤ 0.050992` (`fx_budget`). So every realisation of the artifact with fault budget at most `0.050992` recovers with probability at least `0.9423` per run (`success_at_point`), and GE2021's `expected_runs_printed` gives at most `1.0613` runs. |

The other shared lemmas this needed are in [`Descent/Passes/BitReadoutBound.lean`](../../../Descent/Passes/BitReadoutBound.lean):
the bit-serial readout's printed budget evaluated exactly (`bitBound_value`) and bounded from above
(`bitWeight_le`, `bitBound_le_cert`). `BitReadoutBudget.bitBound_ge_weight`, the lower bound the
printed row needs, already existed. GE2021's own `ge_value` takes the noiseless bound `≥ 0.9897` as a
premise; with these lemmas it is a theorem at any point of GE2021's readout.

**Inputs, not theorems.** The location counts in `fxCaps` (idle block-rounds from the VM-validated
runtime and the program's 10,283 blocks, and the `.qppm`'s printed `N_L`, `N_T` at the point), and
the assumption that the layers below the `.qppm` realise the rates.
