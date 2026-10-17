# Cain–Xu: from source proof to printed specification

[Semantic guide](../README.md) · [Pass design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)

The logical artifact is checked against the rule-based `.prog → .qppm` chain. Its correctness claim does not rely only on trusting the OCaml emitter.

```mermaid
flowchart LR
  A[Parsed source contract] --> B[Source Hoare proof]
  A --> C[Checked compilation relation]
  B --> D[Transported artifact contract]
  C --> D
  D --> E[Synthesis + located-noise budget]
```

## Checked guarantees

| Entry point | Role |
|---|---|
| [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | Pins parsed gadget/program bodies to the pass-chain output after the specified normalization; derives allocation facts. |
| [ArtifactMeetsSpec](ArtifactMeetsSpec.lean) | Transports source semantics under admission, layout and synthesis premises. |
| [ArtifactMeetsSpecCT](ArtifactMeetsSpecCT.lean) | Uses the certified Clifford+T synthesis policy. |
| [Admission contracts](Admission) | Discharges call and register obligations compositionally rather than by expanding every parameter instance. |
| [EndToEnd](EndToEnd.lean) | Combines the source proof, compilation relation and admission development under the stated requirements and fitting machine layout. |
| [SpecText](SpecText.lean) | Checks that the printed specification is the transported source specification. |
| [PrintedSpec](PrintedSpec.lean) | Proves the parsed printed program row, including synthesis and located logical-noise terms. |
| [GadgetRows](GadgetRows/Theorem.lean) | A library-wide transport theorem; each application still needs the corresponding full source-row premise. |
| [StochasticSuccess](StochasticSuccess.lean) | Under independent stochastic faults (each location, whatever came before, runs as intended with probability at least `1 − q`), the recovery probability is at least `exp(−Λ) (1 − ehTail − 2^{−B} − E)`, `Λ ≥ Σ q/(1 − q)`, positive at any count (`success_probability_printed`, `success_probability_fault`). The artifact states these obligations in its `noise` block (`faults`, `success`, `shots`): `fault_clauses` shows the printed lines are the row's, `success_probability_printed` proves the `success` line and `expected_runs_printed` the `shots` line (expected runs at most `1 / (exp(−Λ)·b)`). At the paper's rates, over the locations of the 3,169-year run (LP24 block-rounds, CCZ states, the `\|T>` states of the certified synthesis words the listing walks, and each `\|Y+>` preparation as a system request at one code surgery's memory-rate cost, `1.4·10⁻¹⁰`), `Λ ≤ 43,204` (`cx_budget`): a bound of about `10⁻¹⁸⁷⁶³`. The paper point's declared `tSynth` is not the words' (`22,843,467` declared `\|T>` requests against `25,606,545` walked). |

## Why the error terms add

Conceptually, if an ideal source output satisfies $`Q`$, compilation has synthesis budget $`E`$, and the declared locations contribute $`L`$, then the transported guarantee is

```math
\|\operatorname{Tr}_{\rm anc}(\rho_{\rm actual}-\rho_Q)\|_1\le E+2L,
\qquad L=p_LN_L+p_TN_T+p_IN_I.
```

The artifact's printed outcome bound is

```math
P(\mathrm{recoverable})\ge1-\mathrm{ehTail}-2^{-B}-E-L.
```

The certified policy, count tables, parsed requirements, layout and a sufficient instantiation fuel are part of this statement. The idle count must bound the schedule's idle locations. Neither the rates nor the physical execution are established merely by printing this row.

The generic gadget theorem does not automatically discharge every source-row/outcome premise. Inspect each instantiation; a block-level arithmetic lemma can be weaker than the complete printed row.

## Recheck

From the repository root, with the Lean dependencies installed:

```powershell
lake build FormalRV.Audit.CainXu2026.Semantic.Compilation.PrintedSpec
```

This target checks the logical printed-spec chain. It does not replay `.sysprog`, prove a physical code's fault distance, or certify the paper's machine timings.
