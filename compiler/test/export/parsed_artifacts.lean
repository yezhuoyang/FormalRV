import FormalRV.Compile.Artifact.ArtifactRead
open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
deriving instance Repr for FormalRV.QParamPPM.PPMGadget
deriving instance Repr for SourceFile
set_option maxRecDepth 20000
#eval show IO Unit from do
  let mut result := "import FormalRV.Compile.Artifact.ArtifactRead\n\n/-! Explicit AST candidates from the independent Lean surface reader.\nThe adjacent raw-reader certificates check these candidates in the kernel. -/\n\nnamespace FormalRV.CompilerArtifactTests.Parsed\n\n"
  for (name, source) in [("Encoded", "encoded_artifact"), ("RepeatPreparation", "repeated_preparation"),
      ("GuardedOverwrite", "guarded_overwrite"), ("GeneralCode", "general_code")] do
    let sourceText ← IO.FS.readFile ("compiler/examples/checked_" ++ source ++ ".qppm")
    let targetText ← IO.FS.readFile ("compiler/test/fixtures/translation/Artifact" ++ name ++ ".qec")
    let some source := ArtifactRead.source sourceText | throw (IO.userError ("source refused: " ++ name))
    let some target := ArtifactRead.target targetText | throw (IO.userError ("target refused: " ++ name))
    result := result ++ "namespace " ++ name ++ "\n\ndef source : FormalRV.QParamQEC.Syntax.SourceFile :=\n" ++ (reprStr source).replace "\n" " " ++ "\n\ndef target : FormalRV.QParamQEC.Syntax.File :=\n" ++ (reprStr target).replace "\n" " " ++ "\n\nend " ++ name ++ "\n\n"
  IO.FS.writeFile "FormalRV/Examples/CompilerExport/ArtifactParsedFixtures.lean" (result ++ "end FormalRV.CompilerArtifactTests.Parsed\n")


