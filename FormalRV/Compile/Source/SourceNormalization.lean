import FormalRV.Compile.Source.SourceLoopNormalization

/-!
# Composed formal and loop renaming of source files

This module composes the existing positional formal renaming with the independently checked loop
renaming. `checkFile` builds the intermediate source `formals` from the original source and the actual
formal names, and `formal_stage`, `loop_stage`, `program` and `public_header` give the two stages and
their composition; neither a replacement source body nor a resource inequality is supplied by the
exporter.
-/

namespace FormalRV.Compile.SourceNormalization
open FormalRV.QParamQEC.Syntax FormalRV.QParamPPM

def formals (source target : SourceFile) : SourceFile :=
  { source with gadgets := (source.gadgets.zip target.gadgets).map fun (a, b) ↦
      { a with params := b.params, body :=
          a.body.substE (SourceFormalRenaming.substitution (SourceFormalRenaming.renames a b)) } }

def checkFile (source target : SourceFile) : Bool :=
  SourceFormalRenaming.checkFile source (formals source target) &&
    SourceLoopNormalization.checkFile (formals source target) target

theorem formal_stage (accepted : checkFile source target = true) :
    SourceFormalRenaming.checkFile source (formals source target) = true := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact accepted.1

theorem loop_stage (accepted : checkFile source target = true) :
    SourceLoopNormalization.checkFile (formals source target) target = true := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact accepted.2

theorem program (accepted : checkFile source target = true)
    (original : source.progBody = some p) (normalized : target.progBody = some q) :
    SourceLoopNormalization.check source.params p q = true := by
  exact SourceLoopNormalization.program (source := formals source target) (target := target)
    (loop_stage accepted)
    (by simpa only [formals] using! original) normalized

theorem public_header (accepted : checkFile source target = true) :
    { target with gadgets := source.gadgets, progBody := source.progBody } = source := by
  have h := SourceLoopNormalization.header (loop_stage accepted)
  have retained := congrArg
    (fun f : SourceFile ↦ { f with gadgets := source.gadgets, progBody := source.progBody }) h
  simpa only [formals] using! retained

#verify_clean formal_stage
#verify_clean loop_stage
#verify_clean program
#verify_clean public_header
end FormalRV.Compile.SourceNormalization
