# Jacinto, Gouzien and Sangouard 2026: from the source row to the printed success probability

[Semantic guide](../README.md) · [Audit guide](../../README.md) · [Pass design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)

The logical stage [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) is written by the OCaml
driver `prepare_mapped_qppm --ccx-open`: progc's front end, then the normalisation of the adder's
non-affine placements (`Map_inline`), then the verified pass chain with each Toffoli through one
plain `|CCZ⟩` (S-CCX and S-CCX-OPEN), as the paper's injection does (`appendix_magic_state_v2.tex:38-39`:
regular CCZ states, no Auto-CCZ); no Toffoli is decomposed into seven `T` gates. These modules carry the proved source row (`Composition/Top.jc_top_semantic_full`) to the
artifact, then to its own printed row, with the synthesis error `E` and the located logical error
`L` as separate terms, and to a success probability under independent stochastic faults at the
paper's rates.

```mermaid
flowchart LR
  S[Source row, proved: Composition] --> I[Inlined source: inlined_gAt]
  I --> E[artifact_meets_spec_e2e]
  P[Pins: the artifact is the chain's output] --> E
  A[Admission from contracts] --> E
  E --> R[Printed row: E + located L]
  R --> S["exp(−Λ) form, monolithic point"]
```

## Checked guarantees

| Entry point | Role |
|---|---|
| [Inlined](Inlined.lean) | The Lean mirror of `Map_inline` ([Descent/Passes/MapInline](../../../../Descent/Passes/MapInline/MapInline.lean)) inlines the parsed source, checked by the kernel (`mapInline_jc`); only `jcAdder`'s body changes. `inlined_lit`: the inlined gadgets as a literal list. `side_conditions`: the source is in the covered shapes (no reversed calls, `#i` only in maps, no implicit read named like a formal). `inlined_gAt`: every command the inlined source eventually lowers to is one the source eventually lowers to (`MapInlineSound.mapInline_gAt`). |
| [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | The 28 gadget bodies and the program body of the stored `.qppm` are the pass chain's output on the inlined source with the plain-CCZ form and its open windows (`compileGadgetsW false .plainOpen`, `compileKW false .plainOpen`), checked by the kernel (`qppm_kernel_rfl`). |
| [Admission/](Admission/) | One contract per inlined gadget (`Contracts.K`: register layout `Lay`, wire intervals pairwise apart, record bands, ranks by depth), each gadget's body admitted against its callees' contracts (`Coset`, `Arithmetic`, `Lookup`, `Driver`); `Top.libKP`: the library; `Top.main_admitted`: the program body at every point meeting the row's `requires` (`JcReq`), quantum width `tBase + bits`. The measured adder's ten members are inlined and get `False`. |
| [EndToEnd](EndToEnd.lean) | `inlined_source_contract`: the proved source row holds of every command the inlined source lowers to. `artifact_meets_spec_e2e`: `Jacinto2026.qppm` meets `jacinto2026` (its `ensures` and `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`) on every fitted realisation, within `2·10⁻⁹` per synthesis request of the instantiated artifact (certified Clifford+T policy); no source-contract, admission or synthesis hypothesis. `artifact_checked`: the artifact passes the located checker. |
| [PrintedSpec](PrintedSpec.lean) | `artifact_meets_printed_spec`: the parsed printed row, `ensures … within ‖Tr_anc(.)‖₁ ≤ E + 2L` and `Pr[ ehRecoverable(…) ] ≥ (1 − ehTail − 2^{−ehB}) − E − L`, for every located realisation, from the row's premises alone. `E` is the readout's budget with its last window apart ([SplitReadoutBudget](../../../../Descent/Passes/Budget/SplitReadoutBudget.lean): `splitBound`, equal to `recycledWeight` at `numFullExp + 1` windows); the noise counts, which read the tables `T`, `KC`, `KCbar`, are checked against the gadgets by the kernel. The printed width is `bits + tBase` (`record_of_row`). |
| [StochasticSuccess](StochasticSuccess.lean) | `success_probability_with_faults`: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)` under independent stochastic faults of budget `Λ`; the `success` and `shots` lines of the noise block. At the monolithic point (`success_at_point`): `ehB = 3` (the largest the runway guard admits at `c_pad = 28`), `1 − ehTail − 2^{−3} ≥ 0.87`, `E ≤ 10⁻⁴`, and at the paper's rates over the locations of the 45.1-day listing of record `Λ ≤ 0.6316`, so recovery has probability at least **0.4625 per run** (at most 2.17 runs expected). |
| [SpecText](SpecText.lean) | The artifact's `spec` blocks are the source's, transported by P8 (`spec_transport_def`, kernel-checked on the parsed rows; `#spec_text_transport` on the text, clause by clause): `specs_are_the_transport`. The source specifies 5 units (`hadamards`, `jcAdder`, `jcMultiplyAdd`, `jcRecycled`, the program); the other 24 gadgets are printed `ensures unspecified within E_u + 2 * (L_u)` (`bare_units`); 29 artifact rows in all, 2 with a synthesis budget (`spec_counts`). |
| [GadgetRows/](GadgetRows/) | `Theorem.jacinto2026_gadget_rows`: every gadget row of the artifact meets its printed located row, given its source row (`LibRows.lib_row_located_with` on the rows read from both files, `Facts.jc_facts`, the admission contracts `Admission.libKP` and the plain-CCZ Toffoli form `.plainOpen`). The hypotheses: the call meets its admission contract, the outcome records are data, the count tables agree, and for `jcRecycled`, the one row with a synthesis budget, the call's synthesis error is within it. |

## The numbers at the monolithic point

| Term | Value | Source |
|---|---|---|
| `ehTail(1003, 1023, 2^1030, 2^1006)` | `≈ 0.004` | Ekerå–Håstad's lattice step, GE2021's parameters (`PaperPointRequires.bound_at_point`) |
| `2^{−ehB}` | `2^{−3}` | the runway guard `4^(ehB+1)·(2·numMults·(numWinMul+2)) ≤ 2^cm` at `c_pad = 28` (`guard_at_point`) |
| `E` | `≤ 10⁻⁴` | 3029 bits, each at most `29·10⁻⁹ + 2⁻²⁸` under the certified Clifford+T policy (`printed_budget_at_point`) |
| block-rounds | `30,019,364,643,596,093` + `39,999,020,688,784` chunks | `vm.json` `location.block_rounds` (1,075 ns rounds); the other allocated qubit-time in `1,225`-qubit block-rounds |
| per block-round | `(1/10)·(100/743)^18 ≈ 2.1·10⁻¹⁷` | the paper's Eq. (1) at `p = 10⁻³`, `d = 35` (`PaperModel.idle 35`, `jcRateBlock_eq`) |
| magic states | `1,604,348,336` CCZ + `30,297,360` `|T⟩` at `2.1·10⁻¹³` | `vm.json` opcode counts; factory 4's output error (`tab: factories`) |
| `|Y+⟩` | `3,275,335,325` at `35 × 2.1·10⁻¹⁷` | one logical measurement's `d` rounds |
| `Λ` | `≤ 0.6316` | `jc_budget` |
| success per run | `≥ exp(−0.6316)·0.8699 ≥ 0.4625` | `jc_value`, `success_at_point` |

The location counts and rates are inputs read from the recorded VM run and the paper; the theorem
takes the realisation's budget `Σ q/(1 − q) ≤ 0.6316` as its hypothesis.
