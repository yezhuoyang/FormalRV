# Gidney2025 · linking the proof to the compiled artifact

[Semantic guide](../README.md) · [Paper audit](../../README.md) · [Physical results](../../Resource/README.md)

The OCaml compiler writes `Gidney2025.qppm/`. Lean reparses the source and artifact, checks their relationship, and transports the source specification to the compiled program. A theorem about a separately described circuit would not establish this connection.

```mermaid
flowchart LR
    A[Parsed source + source contract] --> B[Checked pass-chain equality]
    B --> C[Admission from requires]
    C --> D[Compiled contract + error budget]
```

## What each check establishes

| Check | Evidence | Scope |
|---|---|---|
| Artifact is the compilation | [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | 52 gadget bodies and the program match the normalized pass-chain output with the `S-CCX` window rule (`compileKW false .plain`: each Toffoli through one plain `\|CCZ>` state); allocation supplies no-reuse properties |
| Meaning is preserved | [ArtifactMeansSource](ArtifactMeansSource.lean) | Observable source/artifact relationship under admitted execution and synthesis policy |
| Source row holds | [TopSemantic](TopSemantic.lean) | Clean input, restored work rails and stated outcome event; the paper’s Assumption 2 (`Assumption2 u`) remains an explicit hypothesis, with the instance’s margin `SuccessMargin u`; the readout gap of theorem T7 is proved from the requirements (`TopReadoutGap.readoutGap_of_top`) |
| Calls are admitted | [Admission/Top](Admission/Top.lean) | Parsed `requires` imply call, placement and bounds obligations; 48 reachable gadgets, call depth at most 12 |
| Approximation is bounded | [ArtifactMeetsSpecCT](ArtifactMeetsSpecCT.lean), [EndToEnd](EndToEnd.lean) | Certified Clifford+T synthesis policy; no separate per-call synthesis premise |
| Printed specification matches | [SpecText](SpecText.lean), [PrintedSpec](PrintedSpec.lean) | The artifact’s parsed row contains the transported assertion and its own synthesis/noise terms |
| Library rows are transported | [GadgetRows/Theorem](GadgetRows/Theorem.lean) | 51 specified rows of 53; generally conditional on the corresponding full-strength source row |
| Paper instance satisfies requirements | [PaperPointEndToEnd](../Validation/PaperPointEndToEnd.lean) | Instantiates the specification at the certified RSA-2048 point, retaining Assumption 2, the readout gap (T7, to be proved) and layout conditions; the margin is proved there |
| Success under independent stochastic faults | [StochasticSuccess](StochasticSuccess.lean) | Each location, whatever came before, runs as intended with probability at least `1 − q`: the useful-pair event has probability at least `exp(−Λ)(1/8 − E)`, `Λ ≥ Σ q/(1 − q)`, under the same hypotheses as the printed row (`success_probability_printed`, `success_probability_with_faults`). The artifact states these obligations in its `noise` block (`faults`, `success`, `shots`): `fault_clauses` shows the printed lines are the row's, `success_probability_printed` proves the `success` line and `expected_runs_printed` the `shots` line (expected runs at most `1 / (exp(−Λ)·b)`). The shot count is proved at the `.qppm` layer; the layers below supply only the time of an attempt. At the paper's rates, over the `.qppm`'s printed counts (`N_L`, 782,383,382 CCZ-type states, one per Toffoli since `S-ACCX-OPEN`, and 2,849 `\|T>` states) and its idle locations for the System row's 6.75 days (415 hot and 7 cold blocks, one round per `1 µs`), `Λ ≤ 1.0397` and the bound is at least `0.0441` per run, at most `22.7` runs expected per useful pair (`g25_budget`, `g25_value`). The shot count of the rows uses the paper's own multi-run event instead: a useful sample at least `exp(−Λ)(0.9252 − E)`, `0.3270` at the same `Λ` ([`PaperPointMultiRun`](../Validation/PaperPointMultiRun.lean), through `rec_success_fault_of_mass` in [RecoverSuccess](RecoverSuccess.lean)) |
| Recovery under independent stochastic faults (any event, any outcome row) | [RecoverSuccess](RecoverSuccess.lean) | The success chain is generic in the event a run is judged by: `TopRecoverRow`'s row tests the Ekerå–Håstad recoverable set (GidneyEkera2021's single-shot event) on the two record words, and `rec_success_fault` gives every realisation with faults of budget `Λ` the recoverable event with probability at least `exp(−Λ)·(b − 2·10⁻⁹·gradBits)` under Assumption 2 for that event (`Assumption2On`) and the instance's margin `RecMargin`. `TopSemantic.top_semantic_of_outcomes` and `ArtifactMeetsSpec.artifact_meets_spec_of` take the outcome clause as a hypothesis; the useful-pair theorems are their instances. Used by `Gidney2025Fixed` at `s = 1`. |

The five unreachable library gadgets receive a false admission precondition; they are not needed for the top-program execution. Two helpers, `gidneyAddMeasured` and `addConstMeasured`, have no source `spec` and print `ensures unspecified`. Transporting a row is not the same as proving every row’s source premise: many local source results are state `Block` assertions without the full outcome column. [GadgetRows/Inst](GadgetRows/Inst.lean) demonstrates a full instantiation for `ventCorrectAt`.

## Two different error sources

Write `E` for the certified synthesis budget, and

```math
\eta=p_LN_L+p_TN_T+p_IN_I,\qquad N_I=V.
```

The printed trace-norm bound is

```math
\|\operatorname{Tr}_{\rm anc}(\rho_{\rm compiled}-\rho_{\rm ideal})\|_1\le E+2\eta,
```

and its conservative useful-outcome bound is

```math
\Pr[\mathrm{good}]\ge\tfrac18-E-\eta.
```

`E` comes from phase-gradient preparation’s rotation synthesis. The located-noise term assumes a per-location disturbance bound for logical, T and idle locations. These are separate contributions: a longer physical schedule increases idle exposure even when the source’s logical gate count is unchanged. A numeric bound for the provisional cold run still needs the corresponding schedule counts and noise rates.

## A useful Hoare view

```math
\{\mathrm{requires}\land\mathrm{clean}\}\ P_{\rm source}\;
\{\mathrm{stated\ rails}=0\land\Pr[\mathrm{good}]\ge1/8\}
```

is transported to the artifact with the error budget above. Source requirements include the modulus, bases, residue primes and table laws; they are not fixed to one small test instance. The paper’s Assumption 2 is an additional named hypothesis (`Assumption2 u`, on the ideal masked state); so is the instance’s numeric margin `SuccessMargin u`. The readout gap of theorem T7 of the S2 repair is proved from the source requirements (`Composition/Success/TopReadoutGap.readoutGap_of_top`) and is no hypothesis.

The cold fused `.qec` used in the physical replay is a different compilation step. Its recorded empty-selection and main-induction proof gaps are documented in the [counterfactual inputs](../../Resource/Inputs/Counterfactual_q1500k/README.md); the `.prog` → `.qppm` theorem does not discharge them. Nor is there an end-to-end Lean theorem for the staged `.qec` → `.sysprog` scheduler.

## Recheck

```sh
lake build FormalRV.Targets.Gidney2025
```

Run from the repository root with the pinned Lean toolchain. See the [semantic guide](../README.md) for source-aware rebuilds and the dated closure history.
