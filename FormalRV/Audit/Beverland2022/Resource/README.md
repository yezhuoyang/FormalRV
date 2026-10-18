# Resource audit

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

The shared Clifford-frame pass now recognizes when an entire pending frame is
a Pauli up to global phase, using its existing signed conjugation. It emits that
Pauli correction directly and preserves unresolved Clifford frames. Complete
PSSPC generation and exact regeneration pass: 1,770,512 bytes, MD5
`156d99b0ab28d0c6351f10750bcb01b2`. Reported region exits fall from 19 to 18;
76 static quarter sites remain in 13 bodies, with two recursive call boundaries
and one unresolved symbolic separation. This improves frame recovery without
establishing full PSSPC packing or supplying missing machine services.

The installed QEC adds the existing `--opt fuse-cx`, `--opt fuse-cz` and
`--opt fuse-h` options to `--opt reset-read --opt fuse-hcxh` on the complete
PSSPC QPPM. These select lattice-surgery protocols for recognized CNOT, CZ and
Hadamard sequences. Installation completes with parser readback in 8.1014996
seconds, emitting 8,290,931 bytes, byte-identical to the initial scratch run.
The compiler reports 26 CX, six CZ, four H and six reset selection events;
these include allocation retries and are not executed gate counts. Three actual
reset applications retain source records and have proved separation obligations.
Requirements remain on 43 gadgets, with 33 readable entry clauses. The 76 QPPM
quarter sites and 126 QEC layout obligations remain. File size is not a physical
resource estimate; this is protocol selection, not full PSSPC packing or a
System/VM result. The previous 8,552,775-byte stage's missing-`react` refusal is
retained as historical evidence; the unchanged machine preflight was not rerun.

The historical run repeated with compiler commit `53467af1` applies
the existing `--opt fuse-hcxh` option to the then-installed PSSPC QPPM, using
distance-13 surface code. It completes in 8.98 seconds with parser readback and
two H–CX–H-to-CZ fusions, emitting 11,494,861 bytes of QEC to session scratch.
The driver reports 48 source gadgets after entry wrapping: 47 original gadgets
plus one entry wrapper, also 48 emitted gadgets total. It retains 43 gadgets
carrying requirements, 33 readable entry clauses and 126 open layout obligations.
The source QPPM and its 76 residual data-quarter sites are unchanged. This
QEC-only optimization does not establish full PSSPC packing or supply the missing
machine input `react`; that fusion-only variant remained in scratch.
[DirectCompiler.log](Reports/DirectCompiler.log) retains the exact command and output.

The existing OCaml compiler compiles the complete authored Beverland program
through logical QPPM and ordinary distance-13 surface-code QEC. This direct route
uses no paper-specific transformation. Fresh canonical QEC is byte-identical to
the installed root stage. Direct `qec_sys_staged` compilation of the fresh
entry-contract QEC stops at machine preflight, before scheduling or point
admission: the published machine declaration lacks the reaction-time input
`react`. The coupled QPPM-to-System frontend reaches the same refusal.
[DirectCompiler.log](Reports/DirectCompiler.log) records the commands and results.

The recorded direct-pipeline checkpoint emitted 167,627 bytes of QPPM and
1,610,481 bytes of canonical QEC. Its `--entry-contract` variant was 1,621,638
bytes, retaining the 42 original source gadgets and carrying 33 readable
top-level clauses through one added entry wrapper (43 gadgets total), with 114
open layout obligations. Current PSSPC generation is reported separately below.

[Inputs](Inputs/README.md) retains the selected Appendix F point and exact primary-source
aggregate counts. [Reports/Validation.md](Reports/Validation.md) separates this direct
compilation result, paper-architecture fidelity, semantic evidence and outstanding inputs.

The selected paper model uses distance-13 surface-code patches and 18 two-level
space-efficient 15-to-1 factories. Its PSSPC construction needs global Clifford-frame
elimination and packing of the resulting general Pauli measurements into its fast data
block. The current ordinary compiler output is not that construction. Consequently its
layout, operation count, or duration must not be compared as if it reproduced the paper's
8.72-million-qubit, 17-hour-43-minute point.

Missing algorithm instance parameters and machine services remain explicit. The paper's
cost equations can be replayed separately as an aggregate model, but that would not bind
the equations to this executable source or provide a VM certificate. No such equivalence
is claimed here.

## Language and full-stack execution

The direct pipeline establishes that the complete source can reach ordinary
QEC. System execution and reproduction of the paper's architecture have separate
requirements.

| Boundary exercised by the actual source | Finding |
|---|---|
| Direct ordinary compiler | Complete source passes `progc` and `prepare_qec`; canonical QEC regenerates exactly. The entry variant adds only the contract wrapper and redirected entry call |
| Recycled exponent wires, conditional feedback and scoped helper ancillas | Compiled using the existing source and logical syntax |
| External CCZ synthesis | All four static seven-T cores use the shared four-T Jones construction on private ancillas; the three data-coupling measurements are explicit. No new factory service or syntax is introduced |
| PSSPC frame elimination | The existing frame pass repeats only when another pass strictly removes quarter sites, reusing the same CCZ transport registry. Shared Pauli recovery at materialization reduces reported region exits from 19 to 18; complete source generation and exact regeneration pass. There remain 76 quarter sites in 13 bodies, two recursive unary-QROM call boundaries, one unresolved separation and output frames. Strict mode still refuses incomplete PSSPC elimination; this is a paper-fidelity optimization gap, not an ordinary compiler failure |
| Private-ancilla rotation synthesis | The scoped path executes the existing certified word policy on a live private ancilla and reaches QEC; literal disjoint-write analysis fixes the loop-entry blocker, with formal certification of the refinement still open |
| Existing Clifford protocol fusions | Complete PSSPC source compiles with reset-read, fuse-hcxh, fuse-cx, fuse-cz and fuse-h: parser readback and exit 0 in 8.1014996 seconds, producing 8,290,931 bytes. Reported CX26/CZ6/H4/reset6 selection events include retries; three actual reset applications have proved separation. Installed and scratch results are byte-identical. File size is not a physical resource estimate |
| QEC contract transport | An opt-in ordinary entry gadget carries 33 readable program clauses using existing syntax; seven rich source predicates remain outside the projection. Both allocation paths pass exact expanded-IR comparisons |
| Published inputs and machine services | Six public or derived inputs, including the exact RSA modulus and generator inverse, gave 61 holds, zero failures and 256 undecidable conditions on the earlier QEC identified in the probe receipt; this probe was not rerun on the installed Pauli-recovery stage. The previous checkpoint's wrong-RSA-size control failed two clauses. System lowering refuses the missing reaction-time input |
| Paper resource result | No admitted full System listing or resource-VM verdict |

These direct runs establish source-to-QEC compilation without new language syntax.
The separate transformation checks identify remaining architecture and contract work. The missing original trace, algorithm parameters
and machine services remain evidence gaps. See [validation](Reports/Validation.md)
for reproducible checks and the distinction between executable tests and proofs.
