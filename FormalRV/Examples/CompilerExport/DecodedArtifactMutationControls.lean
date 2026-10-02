import FormalRV.Examples.CompilerExport.DecodedArtifactControls
import FormalRV.Examples.CompilerExport.ArtifactReadControls

namespace FormalRV.CompilerArtifactTests.DecodedControls

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open ReadControls (sourceBytes targetBytes)

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def sourceMutation : SourceFile :=
  { parsedSource with progBody := some (.forRange "i" (.lit 0) (.var "n")
    (.app (.measP [⟨.lit 0, .z, .q⟩] ⟨.var "i", .c⟩)
      (.cond ⟨.var "i", .c⟩ (.frameP [⟨.lit 0, .z, .q⟩])))) }

private def replaceFrames : Prog → Prog
  | .stmt (.condFrame sels factors) =>
      .stmt (.condFrame sels (factors.map fun f ↦ { f with lkind := .z }))
  | .seq a b => .seq (replaceFrames a) (replaceFrames b)
  | .forRange v lo hi body => .forRange v lo hi (replaceFrames body)
  | p => p

private def targetMutation : File := { parsedTarget with body := replaceFrames parsedTarget.body }
private def dimensionMutation : File := { parsedTarget with codes := [{ code with k := 0 }] }

private theorem source_mutation_read :
    ArtifactRead.source (ArtifactSurface.replaceText sourceBytes "frame X data[0]" "frame Z data[0]") =
      some sourceMutation := by
  simp only [ArtifactRead.source, ArtifactRead.lines, ArtifactSurface.significantChars,
    ArtifactSurface.replaceText, sourceBytes, String.toList_ofList, String.toList_append]
  rfl

private theorem target_mutation_read :
    ArtifactRead.target (ArtifactSurface.replaceText targetBytes "X[LogicData[0][0]]" "Z[LogicData[0][0]]") =
      some targetMutation := by
  simp only [ArtifactRead.target, ArtifactRead.lines, ArtifactSurface.significantChars,
    ArtifactSurface.replaceText, targetBytes, String.toList_ofList, String.toList_append]
  rfl

private theorem dimension_mutation_read :
    ArtifactRead.target (ArtifactSurface.replaceText targetBytes "[[1,1,1]]" "[[1,0,1]]") =
      some dimensionMutation := by
  simp only [ArtifactRead.target, ArtifactRead.lines, ArtifactSurface.significantChars,
    ArtifactSurface.replaceText, targetBytes, String.toList_ofList, String.toList_append]
  rfl

private theorem shape_refuses {s t : String} {source : SourceFile} {target : File}
    (hs : ArtifactRead.source s = some source) (ht : ArtifactRead.target t = some target)
    (hf : ValidationTraversal.checkFile source target environment 16 8 = false) :
    accepted s t = false := by
  cases h : accepted s t with
  | false => rfl
  | true =>
      obtain ⟨c⟩ := DecodedArtifact.check_sound s t environment 1 1 place inventory
        rankProducer identityEncoding 16 8 32 h
      have heS : c.source = source := Option.some.inj (c.sourceRead.symm.trans hs)
      have heT : c.target = target := Option.some.inj (c.targetRead.symm.trans ht)
      have checked := c.encoded.ranked.execution.shape
      rw [heS, heT, hf] at checked
      contradiction

private theorem target_none_refuses {s t : String}
    (ht : (ArtifactRead.target t).isNone = true) : accepted s t = false := by
  cases h : accepted s t with
  | false => rfl
  | true =>
      obtain ⟨c⟩ := DecodedArtifact.check_sound s t environment 1 1 place inventory
        rankProducer identityEncoding 16 8 32 h
      rw [c.targetRead] at ht
      contradiction

theorem semantic_source_mutation_refused :
    accepted (ArtifactSurface.replaceText sourceBytes "frame X data[0]" "frame Z data[0]") targetBytes = false :=
  shape_refuses source_mutation_read ReadControls.target_read (by rfl)

theorem semantic_target_mutation_refused :
    accepted sourceBytes (ArtifactSurface.replaceText targetBytes "X[LogicData[0][0]]" "Z[LogicData[0][0]]") = false :=
  shape_refuses ReadControls.source_read target_mutation_read (by rfl)

theorem parsed_missing_preparation_refused :
    accepted sourceBytes (ArtifactSurface.replaceText targetBytes "prepare |+>" "prepare |0>") = false :=
  target_none_refuses ReadControls.plus_preparation_required

theorem parsed_wrong_dimension_refused :
    accepted sourceBytes (ArtifactSurface.replaceText targetBytes "[[1,1,1]]" "[[1,0,1]]") = false :=
  shape_refuses ReadControls.source_read dimension_mutation_read (by rfl)

#verify_clean source_mutation_read
#verify_clean target_mutation_read
#verify_clean dimension_mutation_read
#verify_clean shape_refuses
#verify_clean semantic_source_mutation_refused
#verify_clean semantic_target_mutation_refused
#verify_clean parsed_missing_preparation_refused
#verify_clean parsed_wrong_dimension_refused

end FormalRV.CompilerArtifactTests.DecodedControls
