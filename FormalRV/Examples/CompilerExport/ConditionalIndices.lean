import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Source.SourceIndex
import FormalRV.Examples.CompilerExport.ConditionalIndicesFixture

/-! A native factor-splitting regression, and an all-environment check of the loop bound and
measured qubit read from the actual source and emitted QEC files. -/
namespace FormalRV.CompilerExportTests.ConditionalIndices

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ConditionalIndices.qppm"
artifact_text_def targetBytes from
  "FormalRV/Examples/CompilerExport/ConditionalIndicesFixture.qec"
artifact_text_def rotationBytes from "compiler/test/fixtures/translation/ConditionalRotation.qppm"
artifact_qec_def parsedTarget := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some ConditionalIndicesFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some parsedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

def sourceIndices (f : SourceFile) : Option (GExpr × GExpr) := do
  let .forRange _ (.lit 0) hi (.measP [factor] _) ← f.progBody | none
  return (hi, factor.qubit)

def firstMerge : Prog → Option IdxExpr
  | .stmt (.mergeOp [factor] _) => some factor.patch
  | .seq a b => firstMerge a <|> firstMerge b
  | _ => none

def targetIndices (f : File) : Option (IdxExpr × IdxExpr) := do
  let .forRange _ (.lit 0) hi body := f.body | none
  return (hi, ← firstMerge body)

def sourceChoice (a b : Nat) : GExpr :=
  .ifLt (.var "Xlimit") (.var "Ylimit") (.lit a) (.lit b)

def emittedChoice (a b : Nat) : IdxExpr :=
  ArtifactSurface.foldIndex
    (SourceIndex.choose (.var "Xlimit") (.var "Ylimit") (.lit a) (.lit b))

theorem source_indices : sourceIndices ConditionalIndicesFixture.source =
    some (sourceChoice 1 2, sourceChoice 0 1) := rfl

theorem emitted_indices : targetIndices parsedTarget =
    some (emittedChoice 1 2, emittedChoice 0 1) := by decide +kernel

theorem choice_correct (a b : Nat) (vars : VarEnv) (arrays : ArrEnv) :
    (sourceChoice a b).eval vars arrays = (emittedChoice a b).eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays := by
  rw [emittedChoice, ArtifactSurface.foldIndex_correct]
  exact SourceIndex.sound (sourceChoice a b) _ vars arrays (by rfl)

theorem raw_loop_and_qubit_correct (vars : VarEnv) (arrays : ArrEnv) :
    ((ArtifactRead.source sourceBytes).bind sourceIndices).map
        (fun (hi, qubit) ↦ (hi.eval vars arrays, qubit.eval vars arrays)) =
      ((ArtifactRead.target targetBytes).bind targetIndices).map (fun (hi, qubit) ↦
        let env := fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0
        (hi.eval env arrays, qubit.eval env arrays)) := by
  rw [source_read, target_read]
  simp only [Option.bind_some, source_indices, emitted_indices, Option.map_some,
    choice_correct]

theorem nested_arithmetic : ArtifactRead.sourceExpr
    "3+(if 1 < 2 then 7 else 3)*2".toList =
      some (.add (.lit 3) (.mul (.ifLt (.lit 1) (.lit 2) (.lit 7) (.lit 3)) (.lit 2))) := by
  rfl

theorem array_index : ArtifactRead.sourceExpr
    "Ztable[if Xlimit < Ylimit then 0 else 1]".toList =
      some (.idx "Ztable" (sourceChoice 0 1)) := by rfl

theorem conditional_power : (ArtifactRead.sourceExpr
    "(if 1 < 2 then 2 else 3)^3^2".toList).map (fun e ↦ e.eval [] []) = some 512 := by rfl

theorem conditional_division : (ArtifactRead.sourceExpr
    "24//(if 1 < 2 then 3 else 2)//2".toList).map (fun e ↦ e.eval [] []) = some 4 := by rfl

theorem headfirst_bound : (ArtifactRead.readSourceFor
    "for 0 <= i < (if Xlimit < Ylimit then 1 else 2) headfirst:".toList).map
      (fun loop ↦ loop .nop) = some (.forRangeH "i" (.lit 0) (sourceChoice 1 2) .nop) := by rfl

theorem descending_bound : (ArtifactRead.readSourceFor
    "for (if Xlimit < Ylimit then 1 else 2) > i >= 0:".toList).map
      (fun loop ↦ loop .nop) = some (.forRangeDown "i" (sourceChoice 1 2) .nop) := by rfl

theorem rotation_fields : ArtifactRead.readSourceRotation
    ("ppmrot(pi/2^(if Xlimit < Ylimit then 2 else 3)) Z data[0] " ++
      "with 1 magic states ancilla[0,if Xlimit < Ylimit then 1 else 2) c[0,2)").toList =
        some (.ppmRot false [⟨.lit 0, .z, .q⟩] (sourceChoice 2 3) (.lit 1)
          (.lit 0) (sourceChoice 1 2) (.lit 0) (.lit 2)) := by rfl

theorem rotation_keyword_index : ArtifactRead.readSourceRotation
    ("ppmrot(pi/2^2) Z data[if with < 1 then 0 else 1] " ++
      "with 1 magic states ancilla[0,1) c[0,2)").toList =
        some (.ppmRot false [⟨.ifLt (.var "with") (.lit 1) (.lit 0) (.lit 1), .z, .q⟩]
          (.lit 2) (.lit 1) (.lit 0) (.lit 1) (.lit 0) (.lit 2)) := by rfl

theorem rotation_file : ((ArtifactRead.source rotationBytes).bind (fun f ↦ f.progBody)) =
    some (.ppmRot false [⟨.lit 0, .z, .q⟩] (sourceChoice 2 3) (.lit 1)
      (.lit 0) (sourceChoice 1 2) (.lit 0) (.lit 2)) := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars rotationBytes
  simp only [String.toList_ofList]
  rfl

theorem malformed_refused :
    (["if 1 < 2 then 3", "if 1 then 2 else 3", "if 1 < 2 then else 3",
      "Ztable[if 1 < 2 then 0 else 1]junk", "(if 1 < 2 then 0 else 1"] : List String).map
        (fun s ↦ ArtifactRead.sourceExpr s.toList) = [none, none, none, none, none] := by rfl

#verify_clean source_read
#verify_clean target_read
#verify_clean source_indices
#verify_clean emitted_indices
#verify_clean choice_correct
#verify_clean raw_loop_and_qubit_correct
#verify_clean nested_arithmetic
#verify_clean array_index
#verify_clean conditional_power
#verify_clean conditional_division
#verify_clean headfirst_bound
#verify_clean descending_bound
#verify_clean rotation_fields
#verify_clean rotation_keyword_index
#verify_clean rotation_file
#verify_clean malformed_refused

end FormalRV.CompilerExportTests.ConditionalIndices
