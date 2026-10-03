import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpecPPM.SpecErrorReflection
import FormalRV.QParamSpecPPM.SpecErrorCongruence

/-! Independently read the authored source and repaired target rows. The three source
quantum triples and all eight written compilation obligations are retained. Resource and
declaration widths remain separate columns; neither is asserted by a quantum-row equality.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RestoredLookupSpecs

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.FromProg FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SpecParse

qparmspec_def segmentSource from "FormalRV/Examples/Lookup/Lookup.prog" for "unaryQROMSegCoh"
qparmspec_def coherentSource from "FormalRV/Examples/Lookup/Lookup.prog" for "unaryQROMCoh"
qparmspec_def programSource from "FormalRV/Examples/Lookup/Lookup.prog" for "lookup"
qparmspec_defs sourceDefs from "FormalRV/Examples/Lookup/Lookup.prog"

qppm_compilation_def segmentTarget from
  "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMSegCoh"
qppm_compilation_def coherentTarget from
  "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMCoh"
qppm_compilation_def programTarget from "FormalRV/Examples/Lookup/Lookup.qppm" for "program"

def quantumColumn (unit : String) (source : SpecBlock) : SpecBlock :=
  { source with unit, resource := [], qWidth := none }

theorem segment_row : segmentTarget =
    SpecErrorEmission.block none (.lit 1) (quantumColumn "unaryQROMSegCoh" segmentSource) := rfl

theorem coherent_row : coherentTarget =
    SpecErrorEmission.block none (.lit 1) (quantumColumn "unaryQROMCoh" coherentSource) := rfl

theorem program_row : programTarget =
    SpecErrorEmission.block none (.lit 1) (quantumColumn "program" programSource) := rfl

theorem definitions : segmentTarget_defs = sourceDefs ∧ coherentTarget_defs = sourceDefs ∧
    programTarget_defs = sourceDefs := ⟨rfl, rfl, rfl⟩

theorem nonempty_triples :
    segmentTarget.assumes.isSome = true ∧ segmentTarget.ensures.isSome = true ∧
    coherentTarget.assumes.isSome = true ∧ coherentTarget.ensures.isSome = true ∧
    programTarget.assumes.isSome = true ∧ programTarget.ensures.isSome = true := by decide

theorem obligations : CompilationChecks.complete segmentTarget_checks = true ∧
    CompilationChecks.complete coherentTarget_checks = true ∧
    CompilationChecks.complete programTarget_checks = true := by decide

theorem source_column (source : SpecBlock) (unit : String) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (command : FormalRV.Framework.BaseCom dim) :
    SpecErrorResolved.approxSpecTriple (quantumColumn unit source) de fuel c dim command ↔
      SpecErrorResolved.approxSpecTriple source de fuel c dim command := Iff.rfl

#verify_clean segment_row
#verify_clean coherent_row
#verify_clean program_row
#verify_clean definitions
#verify_clean nonempty_triples
#verify_clean obligations
#verify_clean source_column

end FormalRV.Audit.CompilationApproximation_2026_09_05.RestoredLookupSpecs
