# Beverland et al. (2022)

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](Resource/Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

This audit targets Appendix F's gate-based nanosecond, physical-error `10^-4`
RSA-2048 estimate in [Assessing requirements to scale to practical quantum advantage,
arXiv:2211.07629v1](https://arxiv.org/html/2211.07629v1). It is an incomplete audit:
the authored algorithm translation has compiler artifacts and checked semantic
components. Full PSSPC packing, the complete machine, and end-to-end
semantic/resource certificates remain open.

The paper discloses a Gidney–Ekerå variant with five-bit exponent and multiplication
windows, coset arithmetic, iterative phase estimation, and no carry runways. Its Rust/QIR
trace is not available in the retained primary sources. The public Microsoft notebook
supplies aggregate counts through `AccountForEstimates`; it is not that circuit.

| Artifact | Scope |
|---|---|
| [Beverland2022.prog](Beverland2022.prog/sources) | Authored parametric implementation candidate using existing syntax and imported GE2021 arithmetic |
| [Beverland2022.qppm](Beverland2022.qppm/sources) | OCaml-generated PSSPC logical stage (`prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz`): every Toffoli is a four-T Jones helper, as in the paper's Eq. 9 |
| [Beverland2022.qec](Beverland2022.qec/sources) | OCaml-generated QEC of that stage: two-tile `SurfaceTwoQubit [[338,2,13]]` data blocks and `Surface [[169,1,13]]` ancillas, four T states per Toffoli |
| [Runtime](Resource/Runtime/README.md) | Layer runtimes as longest paths, and the success probability row by row from the paper's own model |
| [PSSPC implementation](Resource/Inputs/PSSPC/README.md) | External CCZ and symbolic feedback-rotation helpers, signed Clifford-frame transport, and removal of a redundant CX after a corrected X read on the actual source; 73 quarter sites remain executable and full packing is open |
| [Semantic](Semantic/README.md) | Parsed arithmetic transport, coherent preparation, exact reload-multiply-readout cycle, chronological readout coverage and mathematical inverse-Fourier kernel; whole-loop and success composition remain open |
| [Resource](Resource/README.md) | Pinned paper point, generation evidence, and missing system inputs |

The source keeps the unpublished coset padding and two exponent lengths symbolic. It
imports the GE2021 shared stage's individual gadget/spec members using paths relative to
the logical stage's parent directory, excluding the GE2021 program
entry. The new entry prepares the work registers, reuses one five-qubit exponent window,
performs windowed multiplication, and measures/resets that window with adaptive phase
feedback. Passing `gSep = bits` and `pieceLen = bits + cm` selects a single arithmetic
piece: the carry-runway fold/unfold loops have zero iterations. The last exponent window may
be partial. Work registers are discarded after exponent readout; equivalence of this
integration to the required factoring marginal remains a proof obligation.

These are disclosed implementation choices, not a reconstruction certified equal to the
authors' unavailable trace. The source has explicit input/layout/table preconditions and
does not assert an unproved factoring-success postcondition. The root QEC lowers the PSSPC
stage onto two-tile surface-code blocks; it does not realize the paper's complete PSSPC packing
or schedule, so it cannot by itself substantiate the paper's space/time estimate.

No `.sysprog`, VM verdict, or concrete full-program `execution.inputs` is supplied.
Production lowering refuses the retained incomplete machine rather than inventing its
classical reaction and other service parameters. No new language syntax was introduced.
