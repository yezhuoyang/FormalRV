# Multiline approximation emission repair

The OCaml production emitter formerly appended `within ||.|| <= E` to the first physical
`ensures` line. For the saved Shor/Cain/Gidney rows identified by the clause-retention census,
that placed the error inside an unfinished tensor assertion. The repaired helper collects the
whole logical clause before annotation. It also retains inline binders and handles wrapped
suffix tokens. Malformed, duplicated, misplaced, or ambiguous annotations are refused.

Inherited quantum allowance `Es` is retained as `Ec + L*Es`; an authored outcome allowance
`Ps` is retained as `R*Ec + Ps`. Compound factors are parenthesized. Missing continuity inputs
are not assigned a numerical default: direct helpers require them where necessary, and full
OCaml assembly declares fresh `ResourceContinuity` and `ReadoutContinuity` parameters. The
basis-writer readout default remains the explicit `2^(2*dim)` bound, whose normalization and
width premises still require proof. Zero compiler error leaves an exact source row unchanged.

The Lean production path already uses `SpecErrorSurface.annotate`; no shared Lean production
file changed in this repair. Its independent parser and `checkRecurrence` validate the OCaml
output, including all semantic source fields and the two exact error-expression recurrences.
The checks are runtime frontend validation, not a new whole-program semantic theorem.

Coverage uses the current source inputs, without rewriting any canonical `.qppm`:

- `Audit/Vanilla/Shor.prog`: `shor`.
- `Audit/Gidney2025/Gidney2025.prog`: `gidney2025`, `gGradientPrep`.
- `Audit/CainXu2026/CainXu2026.prog`: `cainxu2026`, `cxIQFT`.
- `Audit/CompilationApproximation_2026_09_05/ScopedInheritedRz.prog`: the actual authored
  `1/16` source allowance.
- Synthetic controls cover compound continuity, inline binders, wrapped suffixes, an
  unnormalized input with an authored probability allowance, fresh parameter declarations,
  and explicit rejection cases.

From the compiler directory, run:

```powershell
opam exec -- dune exec test/outcome_emission.exe
opam exec -- dune exec test/quantum_emission.exe -- C:/Users/yezhu/Documents/FormalRV/FormalRV C:/Users/yezhu/.codex/scratch/FormalRV-run-producer-overlay-20260906/quantum-emission
```

The explicit output directory must exist. From the Lake root, with a coherent Lean build:

```powershell
lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/MultilineQuantumEmission.lean C:/Users/yezhu/.codex/scratch/FormalRV-run-producer-overlay-20260906/quantum-emission
```

This session uses the stable producer overlay through its `run-multiline-quantum.ps1` runner.
Results are recorded in `ocaml-quantum-emission-controls.log`,
`ocaml-outcome-emission-after-quantum-fix.log`, and `multiline-quantum-emission-controls.log`.
The malformed saved corpus rows remain historical artifacts until explicitly regenerated and
reverified; repairing the emitter does not retroactively validate them.
