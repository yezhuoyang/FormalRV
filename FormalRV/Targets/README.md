# Targets: Lean build targets

[FormalRV](../../README.md) · [Paper audits](../Audit/README.md) · [Examples](../Examples/README.md) · [Code map](../../docs/codemap/README.md)

The default target, `FormalRV` ([FormalRV.lean](../../FormalRV.lean)), builds the library: the language
stack, the compiler proofs, Shor, Arithmetic and QEC. Each file in this folder is a further target that
imports one group of modules outside it: the examples, one paper audit or construction study, the
cross-paper statements, or the Hoare contracts. `FormalRV.Targets.All` imports the default target and
every other file here, and is what CI builds.

## Targets

| Target | Builds |
|---|---|
| [All](All.lean) | everything: the default target and all targets below |
| [Examples](Examples.lean) | the regression examples and compiler fixtures of [FormalRV/Examples](../Examples/README.md) |
| [AuditShared](AuditShared.lean) | the cross-paper statements of [Audit/Semantic](../Audit/Semantic/README.md): shared composition and readout rules, and the statements that compare papers |
| [HoareContracts](HoareContracts.lean) | the Hoare contracts of the parsed GE2021, Gidney2025, CainXu2026 and Textbook sources, with the shared composition, arithmetic and readout rules they use |
| [GidneyEkera2021](GidneyEkera2021.lean) | the [Gidney–Ekerå 2021 audit](../Audit/GidneyEkera2021/README.md), with its compilation and validation modules and paper point |
| [Gidney2025](Gidney2025.lean) | the [Gidney 2025 audit](../Audit/Gidney2025/README.md), with its compilation and validation tops and the theorems of its S2 repair (residue arithmetic, accumulator deviation, success mass) |
| [CainXu2026](CainXu2026.lean) | the [Cain–Xu 2026 audit](../Audit/CainXu2026/README.md), with its compilation and validation modules and paper point |
| [Zhou2025](Zhou2025.lean) | the [Zhou et al. 2025 audit](../Audit/Zhou2025/README.md): parsed source, Toffoli count, paper model, the compiled `.qppm` and its success probability, layer runtimes |
| [Jacinto2026](Jacinto2026.lean) | the [Jacinto, Gouzien and Sangouard 2026 audit](../Audit/Jacinto2026/README.md): parsed source, space formulas, Toffoli count, source row, the compiled `.qppm` and its success probability, layer runtimes |
| [AliceBob](AliceBob.lean) | the [Alice & Bob cat-qubit audit](../Audit/AliceBob/README.md): paper model, resource rows, layer runtimes, the program's rows and success bound, the compiled `.qppm` |
| [IonQ](IonQ.lean) | the [IonQ 2026 discrete-logarithm audit](../Audit/IonQ/README.md): parsed program, the paper's accounting as exact arithmetic, the success probability of the ideal oracle, the compiled `.qppm` |
| [Beverland2022](Beverland2022.lean) | the [Beverland et al. 2022 audit](../Audit/Beverland2022/README.md), which is incomplete: the translation and its arithmetic, preparation, feedback and readout cells, not factoring success or a physical estimate |
| [Pinnacle](Pinnacle.lean) | the [Pinnacle audit](../Audit/Pinnacle/README.md), which is incomplete: parsed source, shared-body bindings and the compact-lookup release channel |
| [Textbook](Textbook.lean) | the [textbook Shor study](../Audit/Textbook/README.md) on the Gidney–Ekerå machine |
| [GidneyEkera2021Fixed](GidneyEkera2021Fixed.lean) | the [GE2021 construction](../Audit/GidneyEkera2021Fixed/README.md) at `d = 31`: the artifact is GE2021's, its `requires` and success at the checked point, the distance law of its machines |
| [Gidney2025Fixed](Gidney2025Fixed.lean) | the [Gidney 2025 construction](../Audit/Gidney2025Fixed/README.md) at `s = 1`, `d = 27`: the same kinds of statements, and the prime-lane program |
| [CainXuFixedSmallerCode](CainXuFixedSmallerCode.lean) | the [Cain–Xu study](../Audit/CainXuFixedSmallerCode/README.md) on the `[[468, 36, 20]]` lifted-product code: the artifact is Cain–Xu's, and its success bound at an extrapolated block error rate |
| [CainXuFixedFixCode](CainXuFixedFixCode.lean) | the [Cain–Xu study](../Audit/CainXuFixedFixCode/README.md) on LP24 with its canonical logical basis: the artifact is Cain–Xu's |
| [IonQFixed](IonQFixed.lean) | the [IonQ construction](../Audit/IonQFixed/README.md) whose binary GCD is exact on every input: the failure rate at that point and the mean success |

The docstring of each file describes what it builds, module by module, and for several audits what it
does not certify.

## Where a new module goes

A general module is imported by [FormalRV.lean](../../FormalRV.lean). An example module is added to
`Examples.lean`, an audit module to its paper's file here; a new paper gets its own file, imported by
`All.lean`.

## Check

`lakefile.toml` stops each Lean worker at 8 GB; cap the workers with `LEAN_NUM_THREADS=2`.

```
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.All
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.Zhou2025
python3 scripts/build/build_hoare.py
python3 scripts/build/build_hoare.py --target FormalRV.Targets.Zhou2025 --source-directory FormalRV/Audit/Zhou2025
```

Lake does not track the `.prog` and `.qppm` files that binding commands (`prog_def`, `qparmspec_def`,
`qppm_file_def`, ...) read, so after a program stage changes a plain `lake build` can replay a stale
result. [build_hoare.py](../../scripts/build/build_hoare.py) removes the build traces of the binding
modules the target reaches (with `--source-directory`, only those that read that folder) and rebuilds
the target; its default target is `FormalRV.Targets.HoareContracts`, and `--list` prints the bindings
without touching the cache. The Lean workflow
([.github/workflows/lean.yml](../../.github/workflows/lean.yml)) runs on a pull request that touches
the library, and by hand: it builds the default target and `FormalRV.Targets.All`, and later runs
`build_hoare.py`.
