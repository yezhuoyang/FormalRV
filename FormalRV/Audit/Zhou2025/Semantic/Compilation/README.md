# Zhou et al. 2025: from the source row to the printed success probability

[Semantic guide](../README.md) · [Audit guide](../../README.md) · [Pass design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)

The logical stage `Zhou2025.qppm` is checked against the rule-based `.prog → .qppm` chain and
carries the source row to the printed row, with the synthesis error `E` and the located logical
error `L` as separate terms. `EndToEnd` and `PrintedSpec` are stated from the **source contract**
(`SourceContract`): every elaboration of `Zhou2025.prog` meets the row `zhou2025`, including its
outcome clause `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`. The contract is proved by the
recycled-window driver's semantic proof ([Driver](../Composition/README.md), `Driver.source_contract`);
`StochasticSuccess` reads it off the row's own premises (`source_holds`), so its theorems, and
`artifact_meets_row`, assume nothing about the source.

```mermaid
flowchart LR
  A[Source row, proved: Driver] --> D[Transported artifact contract]
  C[Checked compilation, AutoCCZ Toffolis] --> D
  K[Admission from contracts] --> D
  D --> E[Printed row: E + located L]
  E --> F["exp(−Λ) form, Table II"]
```

## Checked guarantees

| Entry point | Role |
|---|---|
| [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | The 41 gadget bodies and the program body are the pass chain's output with the auto-corrected Toffoli form (`compileKW false .autoOpen`, S-ACCX and S-ACCX-OPEN, GE2021's form): each Toffoli takes one `|AutoCCZ>` state, as the paper's MAJ and UMA do (`main.tex:555-559`: a distilled CCZ state whose measurements decide the conditional CZ fix-ups), and none is decomposed into seven `T` gates. Checked by the kernel; allocation facts follow. |
| [Requires](Requires.lean) | `zh_req_of_requires`: the parameter, record-layout and register-layout clauses of the parsed `requires`, with GE2021's define values; `zh_src_req_of_requires`: every clause the source proof reads (arithmetic, coset floor `zhJ0`, Ekerå–Håstad parameters, period guard, factors, tables). |
| [Admission](Admission.lean) | The 40 GE2021 members keep GE2021's contracts and proofs, carried by `libKP_transfer` ([AdmitContractTransfer](../../../../Descent/Passes/Admit/AdmitContractTransfer.lean)); the driver's contract `ZK` and its proof `ok_driver`; `main_admitted` at every point of the row's layout. |
| [EndToEnd](EndToEnd.lean) | `artifact_meets_spec_e2e`: given the source contract, the artifact meets `zhou2025` within the certified synthesis budget, with no admission or synthesis hypothesis. `artifact_checked`: the artifact passes the located checker (no source contract needed). |
| [PrintedSpec](PrintedSpec.lean) | `artifact_meets_printed_spec`: the parsed printed row, `ensures … within ‖Tr_anc(.)‖₁ ≤ E + 2L` and `Pr[ ehRecoverable(…) ] ≥ (1 − ehTail − 2^{−ehB}) − E − L`. `E` is the recycled readout's budget ([RecycledReadoutBudget](../../../../Descent/Passes/Budget/RecycledReadoutBudget.lean): the rotations sit in the window loop, one per earlier bit of the register, at depth `d + 1`). The noise counts are checked against the gadgets by the kernel. |
| [StochasticSuccess](StochasticSuccess.lean) | `source_holds`: the source contract from the row's premises; `artifact_meets_row`: the printed row without it. `success_probability_with_faults`: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)` under independent stochastic faults of budget `Λ`; the `success` and `shots` lines of the noise block. At Table II (`success_at_point`): `ehB = 7` (the largest the coset-index floor admits, `guard_at_point`; `8` fails at the RSA-2048 witness), `1 − ehTail − 2^{−7} − E ≥ 0.9879` with `E ≤ 10⁻⁴`, and at the paper's rates over the locations of the 9,019-day listing of record (on the machine of the seven-audit standard) `Λ ≤ 6.83`, so recovery has probability at least **0.0010 per run** (at most 1,000 runs expected). |
| [IdleCadence](IdleCadence.lean) | Feature F30, storage rounds every 8 ms: the VM's idle cadence splits the block rounds into active and storage rounds (`FormalRV/Descent/Passes/Noise/IdleCadence.lean`, `idleSplit`). The paper states no storage error; both readings of "idle error comparable to gate errors" give `ε_idle ≥ 1.73·10⁻¹⁴`, and at that premise a storage round costs at least `P/R` active rounds (`zh_idle_ratio`), so every split with the VM's coverage charges at least the all-active budget (`zh_idle_not_cheaper`): the cadence cannot raise the 0.0010. |
| [SpecText](SpecText.lean) | The artifact's `spec` blocks are the source's, transported by P8 (`spec_transport_def`, kernel-checked on the parsed rows; `#spec_text_transport` on the text, clause by clause): `specs_are_the_transport`. Every one of the 42 units (41 gadgets and the program) is specified in the source; 2 rows carry a synthesis budget (`spec_counts`). |
| [GadgetRows/](GadgetRows/) | `Theorem.zhou2025_gadget_rows`: every gadget row of the artifact meets its printed located row, given its source row (`LibRows.lib_row_located_with` on the rows read from both files, `Facts.zh_facts`, the contracts `Admission.libKP` and the auto-corrected Toffoli form `compileKW false .autoOpen`); `zhRecycled` is the one gadget row with a synthesis budget. |

## The numbers at Table II

| Term | Value | Source |
|---|---|---|
| `ehTail(1003, 1023, 2^1030, 2^1006)` | `0.00414` | Ekerå–Håstad's lattice step, GE2021's parameters (`noiseless_at_point`) |
| `2^{−ehB}` | `2^{−7}` | the padding guard with the coset-index floor `J0 ≤ 2^13` (`guard_at_point`) |
| `E` | `≤ 10⁻⁴` | 3029 bits, each at most `29·10⁻⁹ + 2⁻²⁸` under the certified Clifford+T policy (`printed_budget_at_point`) |
| `Λ` | `≤ 6.83` | `6.72` memory (6.72·10¹⁵ block-rounds of 1,201 µs and 1.17·10¹¹ qubit-time chunks at `10⁻¹⁵`, the paper's `C·Λ_p^{−(d+1)/2}`), `0.111` magic states (6.90·10⁹ `\|AutoCCZ>` and 3.03·10⁷ `\|T>` at `1.6·10⁻¹¹`), `0.0002` `\|Y+>` (`zh_budget`) |
| success per run | `≥ exp(−6.83)·0.9879 ≥ 0.0010` | `zh_value`, `success_at_point` |

The location counts are the VM's counters for the listing of record
([PaperPoint/vm.json](../../Resource/Reports/PaperPoint/vm.json); merges by lattice surgery at full
distance, on the machine of the seven-audit standard, VM `0a2ebfcc`); the rates are the paper's. Both are stated inputs. Rounds that carry a
transversal gate are charged at the memory rate. Charging every block-round at the paper's per-CNOT
rate (Eq. (4), `1.73·10⁻¹⁴` at one CNOT per round) gives `Λ ≈ 61` and no useful bound. The
listing's 9,019 days, 1,610 times the paper's 5.6 days, enter only through the block-round count.
On the machine before the standard (1,102 µs rounds, 4,359 days) the same accounting gave `Λ ≤ 3.66`
and `0.0254`.
With the listing before (products measured by ladders and cats, 1,003 µs rounds, 4,376 days) the
same accounting gave `Λ ≤ 4.03` and `0.0175`; with the stage before S-ACCX-OPEN (seven-T Toffolis
re-fused by the lowering, a 3,770-day listing), `Λ ≤ 3.48` and `0.0304`. The success
probability row by row, from the paper's own budget down to the System deadline, is in
[Resource/Runtime](../../Resource/Runtime/README.md#success-probability-row-by-row).

## Recheck

```text
lake build FormalRV.Targets.Zhou2025
```

This checks the logical chain from the source program's semantic proof to the printed row and the
Table II arithmetic, and the Table II point at which the `requires` holds
([Validation](../Validation/PaperPointRequires.lean)). It does not evaluate the artifact's footprint
at that point, replay `.sysprog`, or certify the paper's machine, decoder or factories.
