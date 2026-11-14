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
| [Beverland2022.qec](Beverland2022.qec/sources) | OCaml-generated QEC of that stage: single-tile `Surface [[169,1,13]]` blocks for every wire, four T states per Toffoli, each lookup table entry one fan-out merge |
| [Beverland2022.sysprog](Beverland2022.sysprog/sources) | System listing of that QEC at the assumed point (`Resource/Inputs/Assumed`), validated by the resource VM in strict mode on the machine of the seven-audit standard (`Resource/Inputs/Standard`): 403.5 days per shot on 3,124,970 qubits |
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
stage onto single-tile surface-code blocks and still executes the Clifford quarter rotations of
the Jones Toffoli helpers; it does not realize the paper's complete PSSPC packing or schedule.

The System listing is compiled and checked at our assumed point and machine
(`Resource/Inputs/Assumed`), where the paper leaves the parameters and services open; the
retained public machine (`Resource/Inputs/paper_ns_e4.machine`) stays incomplete.
