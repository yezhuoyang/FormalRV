# QParamSpecPPM: specifications and compilation proofs for `.qppm`

[FormalRV](../../README.md) · [Language: QParamPPM](../QParamPPM/README.md) · [Source specifications: QParamSpec](../QParamSpec/README.md) · [Pass chain](../Descent/Passes/README.md) · [Next layer: QParamSpecQEC](../QParamSpecQEC/README.md)

This folder says what a spec block of a `.qppm` program means and proves that compiled programs meet
it. A `.qppm` row keeps the source's `requires`, `assumes`, `ensures` and `outcomes`, adds to
`ensures` an error term `within ||Tr_anc(.)||_1 <= E` (synthesis error plus located logical error),
relaxes each `outcomes` probability by the matching error, and counts PPM resources (`meas`, `frame`,
`magicT`, ...). The folder holds the readers that make an artifact's rows Lean constants, the obligation `ppmSpecSat`
(the source's `specTriple` on the `.qppm` program's denotation `ppmDenote`), the compilation checker
`Verified` with its eight checks, and the per-gate capsules, certificates and allocator facts that
prove compiled gadgets. The examples and the paper audits' `Semantic/Compilation` folders consume it;
the pass chain's endpoint ([Descent/Passes](../Descent/Passes/README.md)) states its rows in the
trace-norm form read here.

## Example

The `.qppm` spec of the Primer's `mz` gadget, from [primer.qppm/mz.spec.qppm](../Examples/Primer/primer.qppm/mz.spec.qppm)
(the `outcomes` line is shortened here to its first bound; the file states all four):

```
spec mz:
  requires   q0 < dim  ∧  0 < phaseDen  ∧  cb + 2 ≤ dim  ∧  q0 + 1 ≤ cb
  assumes    {{ (cos(theta) * |0⟩_q[q0])
  + ((ω(phaseNum, phaseDen) * sin(theta)) * |1⟩_q[q0]) }}
  ensures {{ |0⟩_q[q0] }}  within ||Tr_anc(.)||_1 <= 2 * (pL * NL_mz(q0, cb) + pT * NT_mz(q0, cb) + pI * N_I)
  outcomes Pr[ c[cb] = 0 ]  ≥  ((cos(theta))^2) - (pL * NL_mz(q0, cb) + pT * NT_mz(q0, cb) + pI * N_I) ∧ …
  resource   { meas: 1, frame: 1, magicT: 0, synthEps: 0 }
```

The `within` clause means: from every valid input meeting `assumes` with the fresh resources clean,
the output $`\rho'`$ has a state $`\sigma`$ meeting `ensures` with
$`\lVert\mathrm{Tr}_{\mathrm{anc}}(\rho'-\sigma)\rVert_1\le E`$, where `anc` is everything the program
allocates beyond its `q` and `c` registers (`TraceNormRow` in
[Descent/Passes/TraceNormSpec.lean](../Descent/Passes/TraceNormSpec.lean), read by
[Surface/TraceNormSurface.lean](Surface/TraceNormSurface.lean)). `pL`, `pT` and `pI` are the error rates
of a logical measurement or `|Y+>` preparation, a magic state and an idle location, and `NL_mz`,
`NT_mz` the gadget's counts, declared in the artifact's `noise` block
([Surface/NoiseSurface.lean](Surface/NoiseSurface.lean)). On the noiseless machine,
`MzPPMSpecSat.mz_ppmSpecSat_at_cb_succ` ([Examples/Primer/MzPPMSpecSat.lean](../Examples/Primer/MzPPMSpecSat.lean))
proves `ppmSpecSat` of the exact row (the source's clauses, `qppm_source_row_def` in
[Examples/Primer/SpecTargets.lean](../Examples/Primer/SpecTargets.lean)) for the parsed body, with the
measurement ancilla at `cb + 1`; `MzCheckedCompilation.verified`
([Examples/Primer/MzCheckedCompilation.lean](../Examples/Primer/MzCheckedCompilation.lean)) passes the
eight checks of `CompilationChecks.all`, and `checkedTarget_transport` there shows that the printed row
is the exact row transported with `mz`'s logical-error term.

## Layout

| Folder | What it holds |
|---|---|
| [Semantics/](Semantics/) | What a row means: `ppmDenote` and `ppmSpecSat` ([Obligation](Semantics/Obligation.lean)), resource-local junk with `ppmSpecSat_of_resourceLocal` ([ResourceLocal](Semantics/ResourceLocal.lean)), lowering on clean inputs, approximate `ensures`, `outcomes` and sources, the transport of a ket row, and the vacuity of a program that annihilates the state. |
| [Surface/](Surface/) | Readers of artifact text: `qppm_def`, `qppm_file_def` ([FromQppm](Surface/FromQppm.lean)) and `qppm_file_def_kernel` for a large file ([FromQppmKernel](Surface/FromQppmKernel.lean)); the spec-block parser and `qppm_compilation_def` ([SpecParse](Surface/SpecParse.lean)); trace-norm and located rows ([TraceNormSurface](Surface/TraceNormSurface.lean)); the `noise` block ([NoiseSurface](Surface/NoiseSurface.lean)); the exact row against the printed row, `qppm_source_row_def` ([SourceRowSurface](Surface/SourceRowSurface.lean)); the eight checks ([CompilationChecks](Surface/CompilationChecks.lean)); `compilePPM` and `railNorm` ([PPMCompileNorm](Surface/PPMCompileNorm.lean)); `synthEps` ([SynthError](Surface/SynthError.lean)); resource claims `specPPMCostOK` ([Spec](Surface/Spec.lean)). |
| [CompilationClauses/](CompilationClauses/) | The meaning of the eight checks (`Verified`, `Verified.sound`) and the transfer of source `outcomes` through a compiler certificate. |
| [Capsules/](Capsules/) | Per-gate capsules at the allocator boundary: measurement, Pauli frames, π/4 and `T` rotations, the `CX` and `H` certificates, conditional and retained frames. |
| [Certificates/](Certificates/) | Certificates of the pending-run compiler and structural certificates; exact runs, loops and operator-norm factors; their approximation ([COMPILATION_APPROXIMATION.md](Certificates/COMPILATION_APPROXIMATION.md)). |
| [GateDictionary/](GateDictionary/) | Source gate to PPM rotation dictionaries: matrices, Pauli and frame entries, the `Rz` rule, commutation and exchange of Pauli-product axes. |
| [PrimitiveRuns/](PrimitiveRuns/) | Merged runs of primitive rotations before resource scoping: checked compilation and freshness, allocation, regions, intervals and run certificates. |
| [ScopedPackets/](ScopedPackets/) | Compilation packets after the resource scoper: runs, calls, branches, loops, measurement, readout and `Rz` truncation. |
| [Allocator/](Allocator/), [AllocatorTransport/](AllocatorTransport/) | The state transitions of the allocator `allocCircAt` ([QParamPPM/ToCirc.lean](../QParamPPM/ToCirc.lean)) through branches, loops and scopes; its results carried through printed, reassociated and normalized forms, named records, bounded loops and relocation. |
| [Regions/](Regions/) | Interval capsules over fresh records and their composition, `H` regions, conditional approximation. |
| [Amplification/](Amplification/) | Operator-norm continuity and contraction bounds of concrete resource maps. |
| [Source/](Source/) | Source execution certificates and substitution at call boundaries. |
| [Pins/](Pins/) | `#guard` checks of reader and lowering shapes on `.qppm` files bound by `qppm_def` ([Pins](Pins/Pins.lean)). |
| [ErrorRows/](ErrorRows/), [Resources/](Resources/), [RecursiveResources/](RecursiveResources/) | The emitted error column, the resource column and guarded resource equations of recursive gadgets, imported by the Lean `.qppm` emitter `scripts/emitters/EmitQppmExamples.lean`. |
| [SpecTransport/](SpecTransport/), [Production/](Production/) | Transport of a source spec through a scoped packet, and the generated-draft producer built on it. |

## Entry points

- `ppmDenote`, `ppmSpecSat`, `ppmSpecSat_nonvacuous` ([Semantics/Obligation.lean](Semantics/Obligation.lean)); `ppmSpecSat_of_resourceLocal` ([Semantics/ResourceLocal.lean](Semantics/ResourceLocal.lean)).
- `Verified`, `Verified.sound` ([CompilationClauses/CheckedCompilation.lean](CompilationClauses/CheckedCompilation.lean)); `CompilationChecks.all` ([Surface/CompilationChecks.lean](Surface/CompilationChecks.lean)).
- The commands `qppm_def`, `qppm_file_def`, `qppm_compilation_def`, `qppm_tracenorm_def`, `qppm_locrow_def` and `qppm_source_row_def` ([Surface/](Surface/)), which declare constants equal to parses of an artifact.

## Check

- `lake build FormalRV.Examples.Primer.MzPPMSpecSat` and `lake build FormalRV.Examples.Primer.MzCheckedCompilation` check the example.
- The default target `lake build FormalRV` builds most modules here and `lake build FormalRV.Targets.All` a few more. All of `ErrorRows/`, `Production/`, `RecursiveResources/`, `Resources/` and `SpecTransport/`, and parts of `Amplification/`, `Regions/`, `ScopedPackets/` and `Surface/`, are outside every build target ([docs/codemap/outside_targets.txt](../../docs/codemap/outside_targets.txt)): `lake build` does not check them.
