# Jacinto, Gouzien and Sangouard 2026: from the source row to the artifact

[Semantic guide](../README.md) · [Audit guide](../../README.md) · [Pass design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)

The logical stage [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) is written by the OCaml
driver `prepare_mapped_qppm --ccx`: progc's front end, then the normalisation of the adder's
non-affine placements (`Map_inline`), then the verified pass chain with each Toffoli through one
plain `|CCZ⟩`. These modules carry the proved source row (`Driver/Top.jc_top_semantic_full`) to the
artifact.

```mermaid
flowchart LR
  S[Source row, proved: Driver] --> I[Inlined source: inlined_gAt]
  I --> E[artifact_meets_spec_e2e]
  P[Pins: the artifact is the chain's output] --> E
  A[Admission from contracts] --> E
```

## Checked guarantees

| Entry point | Role |
|---|---|
| [Inlined](Inlined.lean) | The Lean mirror of `Map_inline` ([Descent/Passes/MapInline](../../../../Descent/Passes/MapInline.lean)) inlines the parsed source, checked by the kernel (`mapInline_jc`); only `jcAdder`'s body changes. `inlined_lit`: the inlined gadgets as a literal list. `side_conditions`: the source is in the covered shapes (no reversed calls, `#i` only in maps, no implicit read named like a formal). ★★★ `inlined_gAt`: every command the inlined source eventually lowers to is one the source eventually lowers to (`MapInlineSound.mapInline_gAt`). |
| [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean) | The 28 gadget bodies and the program body of the stored `.qppm` are the pass chain's output on the inlined source with S-CCX (`compileGadgetsW false .plain`, `compileKW false .plain`), checked by the kernel (`qppm_kernel_rfl`). |
| [Admission/](Admission/) | One contract per inlined gadget (`Contracts.K`: register layout `Lay`, wire intervals pairwise apart, record bands, ranks by depth), each gadget's body admitted against its callees' contracts (`Coset`, `Arithmetic`, `Lookup`, `Driver`); ★★★ `Top.libKP`: the library; `Top.main_admitted`: the program body at every point meeting the row's `requires` (`JcReq`), quantum width `tBase + bits`. The measured adder's ten members are inlined and get `False`. |
| [EndToEnd](EndToEnd.lean) | `inlined_source_contract`: the proved source row holds of every command the inlined source lowers to. ★★★★★★★ `artifact_meets_spec_e2e`: `Jacinto2026.qppm` meets `jacinto2026` (its `ensures` and `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`) on every fitted realisation, within `2·10⁻⁹` per synthesis request of the instantiated artifact (certified Clifford+T policy); no source-contract, admission or synthesis hypothesis. `artifact_checked`: the artifact passes the located checker. |

## Not yet proved

The artifact prints its own row with the located logical error, `ensures … within
‖Tr_anc(.)‖₁ ≤ E + 2·L` and `Pr[ ehRecoverable(…) ] ≥ (1 − ehTail − 2^{−ehB}) − E − L`, and a
noise block with the counts `N_L`, `N_T` of `jcRecycled`. The theorem that the artifact meets
that printed row (Zhou2025's `PrintedSpec` is the model; Jacinto's readout loop has its own shape,
full windows then the last), and the success probability under independent stochastic faults at the
paper's rates (Zhou2025's `StochasticSuccess`), are open.
