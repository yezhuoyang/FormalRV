# GidneyEkera2021: Compilation

[Back to semantic index](../README.md)

This folder links the artifact to the source. `GE2021.qppm` is checked against the
rule-based `.prog → .qppm` pass chain (`FormalRV/Descent/Passes`,
[design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)). It does not trust the OCaml compiler
that wrote the file.

- [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean)
  - `gadgets_are_the_compilation`, `program_is_the_compilation`: all 45 gadget bodies and the
    program body are, verbatim, the pass chain's output on the parsed source. They are
    compared after the printer's normalisation and checked in the kernel.
  - `gadgets_no_reuse`, `program_no_reuse`: in every execution, no artifact body prepares an
    ancilla site twice or writes an outcome record twice. This follows from the allocation
    theorem `Alloc.fits`.

- [ArtifactMeetsSpec](ArtifactMeetsSpec.lean)
  - `artifact_meets_spec`: the artifact, read by the per-parameter semantics `groundDenote`
    under a certified synthesis policy, meets the `ge2021Ideal` row's contract approximately
    (`ApproxSemanticAt`). Its output is within `ε ≤ Σ eps` over its synthesis requests, for every
    observable on the data, of a state meeting the row's `ensures` and `outcomes`.
  - It composes the pass chain's endpoint (`ground_endpoint_synth`) with the proved source row
    (`GERunway.rw_top_semantic`) by specification transport (`endpoint_spec`).
  - Two per-point hypotheses remain, both computations: the admission check (`admitLB`) and
    the footprint check (`groundFit`). A symbolic admission proof would remove them.

- [ArtifactMeetsSpecCT](ArtifactMeetsSpecCT.lean)
  - `artifact_meets_spec_ct`: `artifact_meets_spec` under the Clifford+T policy
    (`CliffordT.ctPolicy`). The policy is certified with no hypothesis, from kernel-checked word
    certificates. The error is at most `2·10⁻⁹` per synthesis request of the instantiated artifact
    (`ct_budget_le`). No synthesis hypothesis remains; the admission and footprint checks do.
  - The error bound is checked numerically, independently of the proof, in
    `scripts/cliffordt/`.

- Admission: [Contracts](Admission/Contracts.lean),
  [Adders](Admission/Adders.lean), [Runways](Admission/Runways.lean),
  [Lookup](Admission/Lookup.lean), [ModExp](Admission/ModExp.lean), [Top](Admission/Top.lean)
  - Admission at every parameter point, by contracts (`Descent/Passes/AdmitContract.lean`). Each
    of the 45 gadgets has a precondition (its registers lie below the quantum width `Q`, its
    records in `[Q, D)`, and its operand registers are disjoint) and a rank bounding its call
    depth. Uncalled gadgets have the precondition `False`.
  - The work registers have the multi-piece runway layout. There are `P = ⌈bits/gSep⌉` pieces of
    `pieceLen = gSep + cm` wires, then `P` carry wires (`regW = P·(pieceLen + 1)`). One lookup
    output area of the same width, at `outBase`, holds the looked-up word in `P` blocks of
    `pieceLen + 1` wires; the folds and the runway adder use it as scratch.
    `Runways` admits the gadgets that build, fold, unfold and read this layout:
    - `geShiftUp`, `geSubRunway`, `geInsertRunway(s)` and `gePrepareRunways`;
    - `geFoldOne`, `geUnfoldOne`, `geFoldRunways` and `geUnfoldRunways`;
    - `geCopyFoldedWindow`.

    The piece arithmetic, with products such as `p·(gSep + cm)` and `(v/gSep)·pieceLen`, is
    closed by the `*_facts` and `runway_pos_lt` lemmas.
  - `libK`: every gadget body is admitted under its precondition, each call discharged by the
    callee's contract at a smaller rank. The recursive `unaryQROMSegCoh` is ranked by its depth.
  - `main_admitted`: the program body is admitted at every point meeting the row's layout, as
    decoded from the `requires` by the runway row's decoder (`GERunway.rw_req_of_requires`).
  - Together these replace the per-point admission computation `admitLB`.

- [EndToEnd](EndToEnd.lean)
  - `artifact_meets_spec_e2e`: the artifact meets the `ge2021Ideal` row at every parameter point
    meeting its `requires`. It uses the Clifford+T policy and concludes within its certified
    budget `Σ ctEps` (at most `2·10⁻⁹` per request), and has no admission, synthesis or footprint hypothesis.
  - It concludes that the artifact's footprint is computed at some fuel, and that whenever the
    footprint fits the layout, the artifact's channel meets the row's contract within the
    budget.
  - The remaining hypotheses are the row's own (`requires`, context, tables) and the machine's
    layout: a data region covering the declared registers (`ctrl + 1 + recSlots ≤ D`), then the
    ancilla, record and measurement regions below `dim`.
  - It composes the pins, `ground_endpoint_ct`, the admission contracts, and the source row
    (`GERunway.rw_top_semantic`).

- [PrintedSpec](PrintedSpec.lean)
  - `artifact_meets_printed_spec`: the artifact meets its own `spec program:` row, as parsed from
    `GE2021.qppm` (`qppm_tracenorm_def`), on a machine with logical errors. The file's global
    `noise` specification (`qppm_noise_def`, `QParamSpecPPM/NoiseSurface.lean`) declares
    - the rates: a logical measurement or `|Y+>` preparation errs by at most `pL`, a distilled
      magic state by at most `pT`, in the trace norm on any state of the whole machine;
    - the program's step counts `N_L`, `N_T`, with one count function `NL_g`, `NT_g` per gadget.

    The row reads `ensures … within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)`
    and `outcomes Pr[…] ≥ 1/16 - E - (pL * N_L + pT * N_T + pI * N_I)`: the synthesis error `E` and
    the logical error are separate terms. The file's `noise` block declares located rates: each
    charged step (measurement, `|Y+>`, magic state) is followed by a noise channel within `2·pL`
    or `2·pT` of the identity, each idle carrier-round is one within `2·pI`; `N_L`, `N_T` are the
    program's step counts (one count function `NL_g`, `NT_g` per gadget) and `N_I = V` the number
    of idle locations, which the schedule bounds. The conclusion is `LocatedRow`
    (`Descent/Passes/LocatedNoise.lean`), for every located realisation `N` with at most `V` idle
    locations (`LocatedGround`), with no trace-preservation or per-point hypothesis
    (`artifact_checked`, from `groundOKB_of_admitted`).
    - From every admitted input, the machine's output `ρ'` has a state `σ` meeting `ensures`
      with `‖Tr_anc (ρ' − σ)‖₁ ≤ E + 2L`.
    - `ρ'` itself meets the success bound relaxed by `E` and `L`.

- [SpecText](SpecText.lean): every `spec` block of the artifact is its source block transported by
  P8 with its own error terms (`specs_are_the_transport`, kernel, on parsed rows; and a text check).
- [GadgetRows/](GadgetRows/Theorem.lean): `ge2021_gadget_rows`: for every gadget row of the artifact, the compiled
  gadget meets the row as printed (`E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)`) wherever
  its SOURCE row holds and its call is admitted and fits (`Descent/Passes/LibRows.lean`
  `lib_row_located`; per-gadget tables and transport checked by the kernel over the whole library).
  Rows covered: 45 of 45. The source-row premise is open for most rows: the source proofs of this
  audit establish most gadget rows only in the `Block` form, without outcomes. Instantiated with
  a full-strength source row: `ge2021UnlookPhaseup`, `ge2021Unlookup` (`GadgetRows/Inst.lean`).

    The added hypotheses bind the context's tables to the Clifford+T policy: `synthEps[d] ≥
    ctDepthEps d` (`CliffordTDepth.lean`), `synthBits[d] ≥ ctDepthL d` and `tSynth[d] ≥ ctDepthT d`
    (`CliffordTNoise.lean`); and the row is read at a fuel at which the program instantiates.
  - `noise_tables`, `noise_program`: the kernel renders every gadget's counts and the program's
    and compares them with the printed noise block (`tableOKB`, `renderLin`).
  - `program_budget`: the certified budget of the instantiated artifact is at most
    `windowWeight ctDepthEps`, its requests weighted by their depths. The kernel computes the
    symbolic requests from the artifact (`program_budgetR`, `quiet_lib`).
  - `program_requests`: the instantiated artifact has exactly `windowCount` synthesis requests
    (`program_countE`).
  - `outcomes_on_data`: the success event's records lie in the data region, so the probability
    moves by `E + L` with no dimension factor. `success_probability`: `Pr ≥ 1/16 − E − L`.

The first module is about syntax and resource layout. The second is the channel-semantics
link, under the two computational hypotheses above. The third fixes the synthesis policy, which
makes the error concrete and small. The admission contracts remove the per-point admission
check, and `EndToEnd` states the result with no computational hypothesis. `PrintedSpec` states it
as the artifact's own printed specification.
