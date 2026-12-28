import FormalRV.Compile.FileCertificate.CanonicalDecodedArtifact
import FormalRV.Compile.FileCertificate.ExecutionCertification

/-!
# Producer equalities for explicit artifact receipts

An explicit artifact receipt is returned by its producer when the producer receives the same rank
and encoder witnesses. This module states these equalities (`checked_certify`, `encoded_certify`,
`decoded_certify`, `canonical_certify`, `checked_check`, `encoded_check`, `decoded_check`,
`canonical_isOk`, with `source_complete` and `target_complete`), so concrete raw-file proofs can
reuse checked components without reducing a complete dependent certifier again. They do not
construct missing receipts or establish acceptance for arbitrary compiler output.
-/

namespace FormalRV.Compile.ArtifactCertification

open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement)

variable {sourceText targetText : String} {source : SourceFile} {target : File}
  {environment : Environment} {width logicalWidth dataCapacity : Nat} {place : Placement}
  {inventory : List GroundFactor} {loopBudget callFuel syntaxBudget : Nat}

theorem source_complete
    (h : ArtifactSurface.sourceLines source =
      some (ArtifactSurface.significantLines sourceText)) :
    ArtifactSurface.checkSource sourceText source = true := by
  simp [ArtifactSurface.checkSource, h, ArtifactSurface.significantLines,
    List.map_map, Function.comp_def, String.toList_ofList]

theorem target_complete
    (h : ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target) :
    ArtifactSurface.checkTarget targetText target = true := by
  simp [ArtifactSurface.checkTarget, ← h, ArtifactSurface.significantLines,
    List.map_map, Function.comp_def, String.toList_ofList]

theorem checked_certify
    (c : CheckedArtifact.Certificate sourceText targetText source target environment width place
      inventory loopBudget callFuel syntaxBudget) :
    CheckedArtifact.certify sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget = .ok c := by
  simp only [CheckedArtifact.certify, source_complete c.sourceSurface,
    target_complete c.targetSurface, c.sourceNames, c.targetMetadata, dite_true,
    ExecutionCertification.checked_certify c.quantum, bind, Except.bind]
  rfl

theorem encoded_certify
    (c : EncodedArtifact.Certificate sourceText targetText source target environment width
      logicalWidth place inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.encoded.ranked.execution.code = some c.encoded.ranked.rank.witness) :
    EncodedArtifact.certify sourceText targetText source target environment width logicalWidth
      place inventory producer c.encoded.encoding.witness loopBudget callFuel syntaxBudget =
        .ok c := by
  simp only [EncodedArtifact.certify, source_complete c.sourceSurface,
    target_complete c.targetSurface, c.sourceNames, c.targetMetadata, dite_true,
    ExecutionCertification.encoded_certify c.encoded producer hp, bind, Except.bind]
  rfl

theorem decoded_certify
    (c : DecodedArtifact.Certificate sourceText targetText environment width logicalWidth place
      inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.encoded.ranked.execution.code = some c.encoded.ranked.rank.witness) :
    DecodedArtifact.certify sourceText targetText environment width logicalWidth place inventory
      producer c.encoded.encoding.witness loopBudget callFuel syntaxBudget = .ok c := by
  let associated : EncodedArtifact.Certificate sourceText targetText c.source c.target environment
      width logicalWidth place inventory loopBudget callFuel syntaxBudget :=
    ⟨c.sourceSurface, c.targetSurface, c.sourceNames, c.targetMetadata, c.encoded⟩
  unfold DecodedArtifact.certify
  split
  next hnone => simp [c.sourceRead] at hnone
  next actual hs =>
    have hsource : actual = c.source := Option.some.inj (hs.symm.trans c.sourceRead)
    subst actual
    split
    next hnone => simp [c.targetRead] at hnone
    next actual ht =>
      have htarget : actual = c.target := Option.some.inj (ht.symm.trans c.targetRead)
      subst actual
      have he := encoded_certify associated producer hp
      dsimp only [associated] at he
      rw [he]
      rfl

theorem canonical_certify
    (c : CanonicalDecodedArtifact.Certificate sourceText targetText environment width logicalWidth
      dataCapacity place inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.decoded.encoded.ranked.execution.code =
      some c.decoded.encoded.ranked.rank.witness) :
    CanonicalDecodedArtifact.certify sourceText targetText environment width logicalWidth
      dataCapacity place inventory producer c.decoded.encoded.encoding.witness
      loopBudget callFuel syntaxBudget = .ok c := by
  simp only [CanonicalDecodedArtifact.certify, decoded_certify c.decoded producer hp,
    bind, Except.bind, c.capacity, c.canonical, c.input.accepted, dite_true]
  rfl

theorem checked_check
    (c : CheckedArtifact.Certificate sourceText targetText source target environment width place
      inventory loopBudget callFuel syntaxBudget) :
    CheckedArtifact.check sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget = true := by
  rw [CheckedArtifact.check, checked_certify c]
  rfl

theorem encoded_check
    (c : EncodedArtifact.Certificate sourceText targetText source target environment width
      logicalWidth place inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.encoded.ranked.execution.code = some c.encoded.ranked.rank.witness) :
    EncodedArtifact.check sourceText targetText source target environment width logicalWidth
      place inventory producer c.encoded.encoding.witness loopBudget callFuel syntaxBudget =
      true := by
  rw [EncodedArtifact.check, encoded_certify c producer hp]

theorem decoded_check
    (c : DecodedArtifact.Certificate sourceText targetText environment width logicalWidth place
      inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.encoded.ranked.execution.code = some c.encoded.ranked.rank.witness) :
    DecodedArtifact.check sourceText targetText environment width logicalWidth place inventory
      producer c.encoded.encoding.witness loopBudget callFuel syntaxBudget = true := by
  rw [DecodedArtifact.check, decoded_certify c producer hp]

theorem canonical_isOk
    (c : CanonicalDecodedArtifact.Certificate sourceText targetText environment width logicalWidth
      dataCapacity place inventory loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.decoded.encoded.ranked.execution.code =
      some c.decoded.encoded.ranked.rank.witness) :
    (CanonicalDecodedArtifact.certify sourceText targetText environment width logicalWidth
      dataCapacity place inventory producer c.decoded.encoded.encoding.witness
      loopBudget callFuel syntaxBudget).isOk = true := by
  rw [canonical_certify c producer hp]
  rfl

#verify_clean source_complete
#verify_clean target_complete
#verify_clean checked_certify
#verify_clean encoded_certify
#verify_clean decoded_certify
#verify_clean canonical_certify
#verify_clean checked_check
#verify_clean encoded_check
#verify_clean decoded_check
#verify_clean canonical_isOk

end FormalRV.Compile.ArtifactCertification
