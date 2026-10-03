# Gidney2025: Compilation

[Back to semantic index](../README.md)

This folder links the artifact to the source and to the specification. `Gidney2025.qppm` is
checked against the rule-based `.prog → .qppm` pass chain (`FormalRV/Descent/Passes`,
[design](../../../../../docs/design/PROG_TO_QPPM_PASSES.md)). It does not trust the OCaml compiler
that wrote the file. The structure follows GidneyEkera2021's Compilation folder.

- [ArtifactIsTheCompilation](ArtifactIsTheCompilation.lean)
  - `gadgets_are_the_compilation`, `program_is_the_compilation`: all 53 gadget bodies and the
    program body are, verbatim, the pass chain's output on the parsed source. They are compared
    after the printer's normalisation and checked in the kernel.
  - `gadgets_no_reuse`, `program_no_reuse`: in every execution, no artifact body prepares an
    ancilla site twice or writes an outcome record twice. This follows from the allocation
    theorem `Alloc.fits`.

- [ArtifactMeansSource](ArtifactMeansSource.lean)
  - `source_gadgets_ok`: every call of the library is well formed, and no gadget captures a
    global. Six gadgets read program parameters as globals. The chain's `GadgetsOK` needs only
    that no caller binds, as a formal, a name its callees read (`NoCapture`). The kernel checks
    this with the computed table of transitive globals.
  - `artifact_means_source`: at every parameter point where the source is admitted, the
    artifact's channel is an observable capsule of the source program's channel, within
    `2·10⁻⁹` per synthesis request.

- [TopSemantic](TopSemantic.lean)
  - `top_semantic`: the `gidney2025` row (`Composition/TopRow4`) as the semantic contract the
    pass chain's specification transport reads (`SemanticAt`). Every valid input meeting `assumes`
    is the all-zero state. It runs to a valid state meeting `ensures` (both rails zero) and
    `outcomes` (`Pr[…] ≥ 1/8`).
  - Hypotheses: the paper's Assumption 2 (`Assumption2Gap u δ`, `δ ≤ 1/4`), an explicit gap, and
    trace preservation of the lowered program. At an admitted point, `GroundChannel.source_tracePres`
    supplies the latter.

- [ArtifactMeetsSpec](ArtifactMeetsSpec.lean)
  - `source_semantic`: every source execution at an admitted point meets the row. The source
    executes to `topCmd` (`top_lowering`), which preserves trace because the source is admitted.
  - `artifact_meets_spec`: the artifact, read by `groundDenote` under a certified synthesis
    policy, meets the row approximately (`ApproxSemanticAt`), within `Σ eps` over its synthesis
    requests. It has the per-point admission and footprint checks as hypotheses, like
    GidneyEkera2021's.

- [ArtifactMeetsSpecCT](ArtifactMeetsSpecCT.lean)
  - `artifact_meets_spec_ct`: the same under the Clifford+T policy (`CliffordT.ctPolicy`),
    within `2·10⁻⁹` per synthesis request. No synthesis hypothesis remains. This is the
    compiler's approximation only. The paper's own source-level approximations (truncated
    residues, deviant shots) are inside the source row and Assumption 2, and are not counted again.

- Admission: [Contracts](Admission/Contracts.lean), [Arith](Admission/Arith.lean),
  [Adders](Admission/Adders.lean), [Leaves](Admission/Leaves.lean), [Loops](Admission/Loops.lean),
  [Loop3](Admission/Loop3.lean), [Primes](Admission/Primes.lean),
  [TopReqX](Admission/TopReqX.lean), [Top](Admission/Top.lean)
  - Admission at every parameter point, by contracts with both placements
    (`Descent/Passes/AdmitContractPlaced.lean`). Gidney2025 places 14 calls with `@ shift(…)`.
  - Each of the 48 gadgets the program reaches has a precondition and a rank. The other 5 get
    `False`. No gadget is recursive, and the program's call depth is at most 12.
  - `libK`: every gadget body is admitted under its precondition.
  - `main_admitCall_of_requires`: the program body is admitted at every point meeting the parsed
    `requires`, with quantum width `top` and a data region covering `recTop`.
  - `TopNumX` decodes nine more conjuncts of the same parsed `requires`. No precondition is assumed
    beyond what the `requires` implies.
  - Together these replace the per-point admission computation `admitLB`.

- [EndToEnd](EndToEnd.lean)
  - `artifact_meets_spec_e2e`: the artifact meets the `gidney2025` row at every parameter point
    meeting its `requires`. It uses the Clifford+T policy, within `Σ ctEps`, and has no admission,
    synthesis or footprint hypothesis. Its remaining hypotheses are the row's own (`requires`,
    context, tables), `Assumption2Gap`, and the layout (`recTop ≤ D`, then the ancilla, record and
    measurement regions below `dim`).

- [PrintedSpec](PrintedSpec.lean)
  - `artifact_meets_printed_spec`: the artifact meets its own `spec program:` row as parsed from
    `Gidney2025.qppm` (`qppm_tracenorm_def`), on a machine with logical errors (`NoisyRow`).
    The row reads `ensures … within ||Tr_anc(.)||_1 <= E + ((1+pL)^(N_L)*(1+pT)^(N_T) - 1)` and
    `outcomes Pr[…] ≥ 1/8 - E - ((1+pL)^(N_L)*(1+pT)^(N_T) - 1)`.
  - The two errors are separate terms:
    - `E = Σ rv_i < gradBits . synthEps[gradBits - (rv_i+1) + 1]` is the synthesis error of the
      phase-gradient preparation, the only gadget that requests rotation synthesis
      (`quiet_lib`, `program_budget`, `program_requests`, `gradBound_ge`);
    - the logical-error term comes from the file's `noise` block. Its count functions are checked
      against the gadgets by the kernel (`noise_tables`, `noise_program`).
  - The success records lie in the data region (`outcomes_on_data`).
  - The logical-error term is sound but vacuous at realistic rates. The non-vacuous bound is
    `LocationNoise.success_close`, with counts from the VM schedule (`../../Resource/Reports`).

General lemmas used here, outside this folder:
- `Descent/Passes/GroundChannel.lean`: an admitted source executes to a trace-preserving command
  (`source_tracePres`).
- `Descent/Passes/AdmitContractPlaced.lean`: the contract method with identity and shifted
  placements.

## Limits

- **Assumption 2** stays a hypothesis, by the owner's decision of 2026-09-30.
- **The instance is a parameter.** The `.prog` reads the modulus, base and shift as parameters
  (`modN`, `baseG`, `baseH`, `shT`). It reads the residue primes, their generators and the discrete-log
  tables as arrays (`Pmod`, `Gpr`, `DLG`, `DLH`), and it states their laws as `requires` clauses
  (owner decision 2026-10-01). The rows take every number-theoretic fact from their own `requires`;
  none comes from a fixed instance.
  - `Composition/TopNonvacuous` shows a small admissible point.
  - `../Validation/PaperPointRequires` proves the RSA-2048 paper point admissible from certificates.
  - `../Validation/PaperPointEndToEnd` instantiates `artifact_meets_spec_e2e` and
    `artifact_meets_printed_spec` there.
