# QParamPPM: the logical measurement language

[Documentation guide](../../docs/README.md) · [Conventions](../../docs/reference/CONVENTIONS.md)

A `.qppm` program records Pauli-product measurements, rotations, prepared ports, corrections, calls and
loops; physical code and decoder choices enter later. This folder defines the language one layer
below QParam: its syntax ([Ast](Ast.lean)), the `.qppm` reader and printer ([Parser](Parser.lean),
[File](File.lean), [Render](Render.lean)), its denotation and the arrow to `Circ.denote`
([Denote](Denote.lean)), a branch-sensitive semantics ([Instrument](Instrument.lean)) and the PPM leaves
as circuits ([ToCirc](ToCirc.lean)). The subfolders prove the emitted gadgets (Pauli measurements,
quarter rotations, `T` injection, the `|CCZ⟩` template) are the channels they stand for. The
`.prog` → `.qppm` pass chain (`FormalRV/Descent`), the PPM specifications
([QParamSpecPPM](../QParamSpecPPM/README.md)) and the `.qppm` → `.qec` proofs (`FormalRV/Compile`)
consume it.

`measure Z data[a] Z data[b] -> c[0]` records the parity of two logical Z observables. It preserves
coherence within each parity subspace; it is not equivalent to separately measuring both logical
bits. See also the [PPM semantics](../PPM/Semantics/README.md) and the
[compiler examples](../../compiler/examples/README.md).

| Folder | Subject | Main modules |
|---|---|---|
| [CczTeleport/](CczTeleport/README.md) | The `\|CCZ⟩` template, its Toffoli form (S-CCX) and the `\|AutoCCZ>` template (S-ACCX) as channels: `CCZ` or `CCX` on the data followed by junk invisible to data observables. | [Capsule](CczTeleport/Capsule.lean), [Ideal](CczTeleport/Ideal.lean), [Invis](CczTeleport/Invis.lean) |
| [Pauli/](Pauli/) | The emitted arbitrary Pauli measurement: commutation of symbolic Pauli products, local basis changes, parity ladders of any length, the recorded measurement channel and its resource support. | [PauliAlgebra](Pauli/PauliAlgebra.lean), [PauliLadderChannel](Pauli/PauliLadderChannel.lean), [PauliMeasurementChannel](Pauli/PauliMeasurementChannel.lean) |
| [Quarter/](Quarter/) | The π/4 gadget: the XOR-parity correction, the four-branch gadget against a `\|Y+⟩` ancilla is the rotation at every axis, and the generic quarter channel with its resource junk. | [QuarterRotGeneral](Quarter/QuarterRotGeneral.lean), [GenericQuarterChannel](Quarter/GenericQuarterChannel.lean), [GenericQuarterProduction](Quarter/GenericQuarterProduction.lean) |
| [T/](T/) | `T` injection on an arbitrary Pauli axis: the `T`-state preparation, the emitted prefix, the branch algebra, the recorded channel collapsing to one eighth rotation, its record allocation and resource composition. | [TPreparation](T/TPreparation.lean), [GenericTChannel](T/GenericTChannel.lean), [GenericTProduction](T/GenericTProduction.lean), [TResourceComposition](T/TResourceComposition.lean) |

Files here, besides the language modules above: [CallArgs](CallArgs.lean) (the gadget calls of a
program, with arguments), [CanonExprs](CanonExprs.lean) (expressions re-spelled in the verified normal
form), [ScopedCalls](ScopedCalls.lean) (private resource scopes for gadget calls),
[Synthesis](Synthesis.lean) (a realization for an opaque synthesis request), [DictBridge](DictBridge.lean)
(the symbolic gate dictionary is the verified one), [RotMerge](RotMerge.lean) and
[RotMergeSoundness](RotMergeSoundness.lean) (the deferred Clifford frame as one local rewrite, and the
merger's correctness), [PendingDerivation](PendingDerivation.lean) (derivations of the pending-run
compiler), [LadderConjugation](LadderConjugation.lean) (the `CX` ladder conjugates the parity projector
into the Pauli-product projector), [MeasureResetCore](MeasureResetCore.lean) (the `mz` gadget's
channel), [HLoopEncapsulation](HLoopEncapsulation.lean) and [JunkForget](JunkForget.lean) (an `H` loop
encapsulates `n` Hadamards; its junk is invisible to `forgetRest`),
[RecordedBranchJunk](RecordedBranchJunk.lean) (resource junk of the four recorded branches).
[SEMANTICS_ALLOWLIST.txt](SEMANTICS_ALLOWLIST.txt) lists the declarations that take a `.qppm` program
to a semantic object (a command, a state, a probability or a circuit).

Check: `lake build FormalRV` (every module here except `CallArgs`, which `lake build FormalRV.Targets.All` builds).
