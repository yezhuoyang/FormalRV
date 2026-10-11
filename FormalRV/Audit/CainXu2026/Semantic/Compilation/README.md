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

## Open obligation (2026-10-11)

The theorems of `ArtifactMeetsSpec`, `ArtifactMeetsSpecCT`, `EndToEnd` and `PrintedSpec` take one
explicit hypothesis, `CxLA.LaRunwayRow` (argument `hLA`): the lookup-add step `cxLaRunwayAt`, whose
lookup is now the decoded one, meets its parsed row. It is an argument of each theorem, not an
axiom, and it is the only unproved source row ([full-state rows](../FullState/README.md)).
The compilation relation, the printed-spec text and admission do not depend on it; the decoded
lookup's six gadgets have their admission contracts and proofs in
[Admission/Lookup.lean](Admission/Lookup.lean).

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
