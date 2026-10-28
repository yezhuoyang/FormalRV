# Magic-state injection: exact channels and selected-data instruments

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

This folder proves what consuming a magic state does: exact channel and instrument equations that
keep the injection's classical records. `Canonical/` gives the branch and channel equations of
the canonical T/Y source services: the quarter-rotation capsule and the corrected T prefix.
`Selected/` observes those capsules on a selected data subsystem, with all branch weights and record
writes. The files here treat the injection's external classical records, the discarding of a
disjoint helper, the named T/Y service kets, the rotation contract checked independently of the
compiler's commutation flag, and the certified instruments that connect an actual QEC file to the
exact source channel or unitary. The modules build on `Register`, `Preparation`, `Execution`,
`FileCertificate` and the `QParamPPM` T, quarter and Pauli algebra; the controls in
`Examples/CompilerExport` consume them.

| Folder | Subject | Main modules |
|---|---|---|
| [Canonical/](Canonical/) | Exact equations for the canonical T/Y services: index conversion of the source Pauli axes, reset Kraus terms, quarter-rotation branches, the helper discard and the corrected T-prefix channel. | [CanonicalQuarterExecution](Canonical/CanonicalQuarterExecution.lean), [CanonicalQuarterDiscard](Canonical/CanonicalQuarterDiscard.lean), [CanonicalTComposition](Canonical/CanonicalTComposition.lean), [CanonicalTResetChannel](Canonical/CanonicalTResetChannel.lean) |
| [Selected/](Selected/) | The injection capsules observed on selected data: exact instruments with all branch weights, record writes and records preserved on skipped branches, and symbolic rotations with entangled spectators. | [SelectedTCorrectness](Selected/SelectedTCorrectness.lean), [SelectedTChannel](Selected/SelectedTChannel.lean), [SelectedQuarterInstrument](Selected/SelectedQuarterInstrument.lean), [SelectedRotationInstrument](Selected/SelectedRotationInstrument.lean) |

Files here: [CertifiedInjectionInstrument](CertifiedInjectionInstrument.lean) (complete certified injection instruments),
[CertifiedRotationInstrument](CertifiedRotationInstrument.lean) (QEC rotation file to exact source unitary),
[RotationMatching](RotationMatching.lean) (the exact rotation contract),
[ExternalInjectionBranches](ExternalInjectionBranches.lean) (records of the two-measurement prefix),
[ExternalQuarterExecution](ExternalQuarterExecution.lean) (quarter capsule order with external records),
[InjectionRecordInstrument](InjectionRecordInstrument.lean) (ideal instrument keeping all outcomes),
[DisjointHelperObservation](DisjointHelperObservation.lean) (observation after discarding a disjoint helper),
[NamedInjectionPreparation](NamedInjectionPreparation.lean) (named T/Y service kets).

Check (these modules import every file here):
`lake build FormalRV.Compile.Injection.CertifiedInjectionInstrument FormalRV.Compile.Injection.RotationMatching FormalRV.Compile.Injection.Selected.SelectedRotationInstrument`
