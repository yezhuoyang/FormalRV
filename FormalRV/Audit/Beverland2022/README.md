# Beverland et al. (2022)

This audit targets Appendix F's gate-based nanosecond, physical-error `10^-4`
RSA-2048 estimate in [Assessing requirements to scale to practical quantum advantage,
arXiv:2211.07629v1](https://arxiv.org/html/2211.07629v1). It is an incomplete audit:
the whole program is compiled to every stage, its source success is proved at an assumed
point, and the resource VM validates its System listing there. Full PSSPC packing, the paper's own
inputs and machine, and the admission by the compiler's listing checks are open
([milestones](Resource/Reports/Validation.md#milestones)).

The paper discloses a Gidney–Ekerå variant with five-bit exponent and multiplication
windows, coset arithmetic, iterative phase estimation, and no carry runways. Its Rust/QIR
trace is not available in the retained primary sources. The public Microsoft notebook
supplies aggregate counts through `AccountForEstimates`; it is not that circuit.

| Artifact | Scope |
|---|---|
| [Beverland2022.prog](Beverland2022.prog/sources) | The authored parametric program, with the arithmetic imported from GE2021 |
| [Beverland2022.qppm](Beverland2022.qppm/sources) | OCaml-generated PSSPC logical stage (`prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz`): every Toffoli is a four-T Jones helper, as in the paper's Eq. 9 |
| [Beverland2022.qec](Beverland2022.qec/sources) | OCaml-generated QEC of that stage: single-tile `Surface [[169,1,13]]` blocks for every wire, four T states per Toffoli, each lookup table entry one fan-out merge |
| [Beverland2022.sysprog](Beverland2022.sysprog/sources) | System listing of that QEC at the assumed point (`Resource/Inputs/Assumed`), validated by the resource VM in strict mode on the machine of the seven-audit standard (`Resource/Inputs/Standard`): 403.5 days per shot on 3,124,970 qubits |
| [Runtime](Resource/Runtime/README.md) | Layer runtimes as longest paths, and the success probability row by row from the paper's own model |
| [PSSPC implementation](Resource/Inputs/PSSPC/README.md) | External CCZ and symbolic feedback-rotation helpers, signed Clifford-frame transport, and removal of a redundant CX after a corrected X read on the actual source; 73 quarter sites remain executable and full packing is open |
| [Semantic](Semantic/README.md) | The parsed program reads a recoverable outcome with probability at least 0.9958 at the assumed point (noiseless; the factorisation of RSA-2048, its logarithm and the period guard are premises) |
| [Resource](Resource/README.md) | Pinned paper point, generation evidence, and missing system inputs |

The source keeps the unpublished coset padding and two exponent lengths symbolic. It
imports the GE2021 shared stage's individual gadget/spec members using paths relative to
the logical stage's parent directory, excluding the GE2021 program
entry. The new entry prepares the work registers, reuses one five-qubit exponent window,
performs windowed multiplication, and measures/resets that window with adaptive phase
feedback. Passing `gSep = bits` and `pieceLen = bits + cm` selects a single arithmetic
piece: the carry-runway fold/unfold loops have zero iterations. The last exponent window may
be partial. Work registers are discarded after exponent readout.

These are disclosed implementation choices, not a reconstruction certified equal to the
authors' unavailable trace. The source has explicit input/layout/table preconditions;
its postcondition does not state factoring success. The root QEC lowers the PSSPC
stage onto single-tile surface-code blocks and still executes the Clifford quarter rotations of
the Jones Toffoli helpers; it does not realize the paper's complete PSSPC packing or schedule.

The System listing is compiled and checked at our assumed point and machine
(`Resource/Inputs/Assumed`), where the paper leaves the parameters and services open; the
retained public machine (`Resource/Inputs/paper_ns_e4.machine`) stays incomplete.
