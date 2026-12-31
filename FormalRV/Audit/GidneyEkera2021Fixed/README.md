# GidneyEkera2021Fixed: Gidney–Ekerå's algorithm, verified within a week

**The audit of Gidney–Ekerå 2021 verifies 6,591 years for one factorization. The same program, at a larger code distance and another of its own parameter points, is verified at 5.17 days.** The [GE2021 audit](../GidneyEkera2021/README.md) found its schedule 14.17 days per run at `d = 27`. At that length the paper's own error law expects 12 logical faults per run, so a run succeeds with probability `5.9·10⁻⁶` and `1.7·10⁵` runs are expected. GidneyEkera2021Fixed runs the same program through the same compiler, VM and proofs. It changes only what GE2021's design leaves free: the distance, the windows and runway spacing, and the size of a machine built by GE2021's own per-tile rule. The machine's times that grow with the distance grow with it: the factory cycle `5d`, and the decode, GE2021's 10 µs at `d = 27` scaled with the syndrome volume of a `d`-round window.

[Resource findings and the steps](Resource/README.md) · [Inputs](Resource/Inputs/README.md) · [Semantic proofs](Semantic/README.md) · [All audits](../README.md)

## The result

| | GE2021 audit of record | GidneyEkera2021Fixed |
|---|---|---|
| Program | `GE2021.prog` | `GE2021Fixed.prog` = `code surface d=31` + a `use` of `GE2021.prog`; the parsed source and logical stage are GE2021's (Lean, by `rfl`) |
| Code distance | 27 | 31 |
| Windows `wExp`, `wMul`; runway spacing `gSep`; padding `cm` | 5, 5; 1,024 (2 pieces); 38 | 3, 3; 256 (8 pieces); 44 |
| Machine | title machine: 198 × 62 tiles, 19.25 M qubits, 28 factories, 12,276 decoders | the same per-tile rule at `d = 31`: 248 × 62 tiles, 31.49 M qubits, 36 factories, 30,752 decoders (two per tile) |
| Decode; factory cycle | 9.45 µs, the paper's 10 µs reaction time less a 0.55 µs readout; 135 µs | 15.136 µs = 10 µs·(31/27)³; 155 µs = 5d |
| **Time per run** (VM, strict `--require-specs`) | 14.17 d (1,224,263,449,561,664 ns), peak 17.74 M qubits | **4.876 d** (421,284,068,022,944 ns), peak 29.30 M qubits |
| Logical-fault budget `Λ` of a run | ≤ 12.0326 | **≤ 0.051** |
| **Success per run** (Lean) | ≥ 5.88·10⁻⁶ | **≥ 0.9423** |
| Expected runs | ≤ 1.71·10⁵ | **≤ 1.0613** |
| **Expected time to factor** | 6,591 years | **≤ 5.17 days** |

Both columns use the same evidence classes: a strict VM verdict for the time of a run, and a Lean
theorem for the success of a run under independent stochastic logical faults at stated rates,
charging every logical qubit for every round of the run. GidneyEkera2021Fixed's rates are GE2021's own laws (its
estimator, physical error `10⁻³`) evaluated at `d = 31` instead of 27. The cost is in qubits and
decoders: the machine has 1.64 times GE2021's qubits and 2.5 times its decoders. The expected
space-time volume (machine qubits × expected time) falls from 1.3·10⁵ to 0.45 megaqubit-years. With
GE2021's 10 µs decode and one decoder per tile the same point ran in 4.758 days per run, 5.04 days
expected: the scaled decode costs 2.5% (the lookups and the inverse QFT wait on decodes; the runway
additions do not).

## How the gap closes, step by step

Each step is compiled again from the step before; the [resource findings](Resource/README.md#the-steps) give every figure and its evidence.

1. **Distance 31 alone** (GE2021's own point, title machine re-derived at `d = 31`; VM-validated,
   [point](Resource/Sensitivity/ge2021_point_d31)): 16.57 days per run, `Λ ≈ 0.142`, about 1.16
   runs, **about 19.2 days**. The shot count is solved, but a run takes longer than a week. Idle
   error per block-round falls a hundredfold (`10⁻¹⁵` to `10⁻¹⁷`), and a run lengthens by 17%.
2. **Smaller windows** (3, 3) with four runway pieces: 8.35 days per run (compiler). The compiled
   lookup costs 1.9 ms per table entry, not the paper's `d/2` cycles. A 64-entry table at 2.8 times
   as many lookup-additions is cheaper than a 1,024-entry one.
3. **The unlookup's Hadamards** (new opt-in lowering rule `reset-read-linear`, finding J9): 6.58
   days per run (compiler). GE2021's unlookup measures 2,048 output bits in the X basis. The rule
   that makes that a transversal readout did not fire on the canonical `.qppm`, so every bit took
   three `|Y+>` quarter rotations, 0.1 s per lookup-addition.
4. **Eight runway pieces and a board that holds them** (gSep 256, 248 × 62 tiles, 36 factories, two
   decoders per tile): **4.876 days per run**, VM-validated. The VM refuses steps 2 to 4b on the
   classical bandwidth of their boards: two decoders and 1,920 bits/µs go to every maintained block,
   and each adder piece in flight holds four factories.

## What is verified, and what is assumed

| Claim | Evidence |
|---|---|
| `GE2021Fixed.prog`'s gadgets and program, and `GE2021Fixed.qppm` with its printed row and noise block, are GE2021's | `Semantic/Compilation/ArtifactIsGE.lean` (`rfl` on the parsed files) |
| `GE2021Fixed.qppm` is the verified pass chain's compilation of `GE2021Fixed.prog` | GE2021's `ArtifactIsTheCompilation`, transported |
| GE2021's parsed `requires` holds at the exact numbers the VM reads | `Semantic/Validation/PointRequires.lean` (`point_checks` by the kernel, `requires_at_point` from GE2021's `PointWitness.requires_holds_of`) |
| One run recovers with probability ≥ 0.9423 when its fault budget is ≤ 0.050992; the printed synthesis error is ≤ 3029·3·(29·10⁻⁹ + 2⁻²⁸); the factory's error at (17, 31) is ≤ 1.02·10⁻¹² | `Semantic/Compilation/StochasticSuccess.lean` (`success_at_point`, `printed_budget_at_point`, `factory_law`); the noiseless part is proved at the point, not assumed (GE2021's `ge_value` takes it as a premise) |
| The listing meets every printed contract and the machine's capacities, in 4.876 days, on at most 29.30 M qubits | VM, default mode, `--require-specs`; [`Resource/Reports/PaperPoint`](Resource/Reports/PaperPoint) (`point_folder verify --rerun` re-executes it and prints the same verdict) |
| Every machine the study compiles on prices its distance-dependent times at `d = 31` from the paper's times at `d = 27`, as [GE2021's title machine](../GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine) states them (decode `⌈10 µs·(31/27)³⌉`, decoder input `31² − 1` bits/µs, factories `135 µs·31/27`), and the layer services charge them | `Resource/Runtime/DistanceLaw.lean` (`every_machine_scaled`, `services_priced`; `paper_times_refused`: the rule refuses GE2021's own times at `d = 31`), re-elaborated by CI |
| The `.qec` is the lowering of the `.qppm` at `d = 31` | `prepare_qec` (R1, as GE2021's; two of its rules, `autoccz` and `pipeline-carry`, are not in the verified chain, also as GE2021's) |

**Stated inputs and assumptions.** The fault budget's location counts are inputs to the Lean
budget, not derived in Lean: the `.qppm`'s printed `N_L` and `N_T` at the point
(`export_hierarchy --state-counts`), and the idle block-rounds from the VM's runtime and the
program's 10,283 blocks. The rates are GE2021's laws: `0.1·(100p)^{(d+1)/2}` per block-round at
`p = 10⁻³`, and its two-level factory. As in every audit, the layers below the `.qppm` are assumed
to realise these rates (two decoders per tile keeping pace, the 15.136 µs decode) and supply only
the time of a run. No Lean theorem covers the listing's timing; the VM's scope is the
[VM's](../../../ftq_vm/README.md). The machine is ours: GE2021's per-tile rule, with the board and
the factory count chosen so the program's eight runway pieces fit, and two decoders per tile for the
slower decode. It is not the paper's 19.25 M-qubit board.

## Explore or reproduce

The [source](GE2021Fixed.prog/sources) is two lines. Read the [logical stage](GE2021Fixed.qppm/sources), the
[code-level stage](GE2021Fixed.qec/sources) and the [listing](GE2021Fixed.sysprog/sources) through their
`sources` lists. From the repository root:

```text
lake build FormalRV.Targets.GidneyEkera2021Fixed
ftq_vm/ocaml/_build/default/points/point_folder.exe verify FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/PaperPoint --root . --paper --rerun ftq_vm/ocaml/_build/default/resource_vm.exe
```

The first builds the proofs; the second runs the VM again on the stored listing, machine and
inputs, and compares the verdict. The [resource findings](Resource/README.md#reproduce) give the
commands that compile each stage again (the System compile takes 21 minutes and 11 GB).
