import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Examples.CompilerExport.RotationFixtures
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Actual OCaml rotations receive common quantum certificates for every exponent.
Both signs, mixed disjoint XYZ axes and repeated cancelling YY axes are included. -/
namespace FormalRV.CompilerExportTests.RotationCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def code := CodeRankControls.surface3

def source (negative cancel : Bool) :=
  if cancel then
    if negative then RotationNegativeIdentity.source else RotationIdentity.source
  else if negative then RotationNegative.source else RotationPositive.source

def target (negative cancel : Bool) :=
  if cancel then
    if negative then RotationNegativeIdentity.target else RotationIdentity.target
  else if negative then RotationNegative.target else RotationPositive.target

def environment (exponent : Nat) : Environment := { vars := [("e", exponent)] }

def factors (cancel : Bool) : List PFactorS :=
  if cancel then [⟨.lit 0, .y, .q⟩, ⟨.lit 0, .y, .q⟩]
  else [⟨.lit 0, .x, .q⟩, ⟨.lit 1, .y, .q⟩, ⟨.lit 2, .z, .q⟩]

def ground (cancel : Bool) : List GroundFactor :=
  if cancel then [("LogicData", 0, 0, .y), ("LogicData", 0, 0, .y)]
  else [("LogicData", 0, 0, .x), ("LogicData", 1, 0, .y), ("LogicData", 2, 0, .z)]

def request (negative cancel : Bool) (exponent : Nat) : TargetExecution.Rotation :=
  ⟨negative, exponent, 5, (0, 2), (0, 4), 3, true, ground cancel⟩

def tree (negative cancel : Bool) (exponent : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.rotation (request negative cancel exponent))) .skip

def expanded (negative cancel : Bool) (exponent : Nat) :=
  SourceExecution.expand (source negative cancel).gadgets 8
    (CheckedExecution.sourceContext (environment exponent))
    ((source negative cancel).progBody.getD .nop)

theorem target_expanded (negative cancel : Bool) (exponent : Nat) :
    GuardedTargetExecution.expand (target negative cancel).gadgets 256 8
      (CheckedExecution.targetContext (environment exponent))
      (target negative cancel).body.spine = .ok (tree negative cancel exponent) := by
  cases negative <;> cases cancel <;> rfl

def plan (negative cancel : Bool) (exponent : Nat) :
    DynamicReplay.Plan code (target negative cancel).mergedDecls
      [DynamicFileStructure.initialCursor (environment exponent)]
      (expanded negative cancel exponent)
      (DynamicPreparationMatch.spine (tree negative cancel exponent))
      [DynamicFileStructure.initialCursor (environment exponent)] := by
  have metadata : ExecutionMatch.RotationValid code
      (CheckedExecution.sourceContext (environment exponent)) negative
      (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4)
      (request negative cancel exponent) := by
    cases negative <;> cases cancel <;>
      simp [ExecutionMatch.RotationValid, BandRelocation.Relocated, request, ground, environment,
        CheckedExecution.sourceContext, Instrument.Context.index, code,
        CodeRankControls.surface3, factorsCommute, nexpr_eval]
  have resolved : ExecutionMatch.groundSource code
      (DynamicFileStructure.initialCursor (environment exponent)).matching.ports.addressing
      (CheckedExecution.sourceContext (environment exponent)) (factors cancel) =
        some (request negative cancel exponent).factors := by
    cases cancel <;>
      simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, factors, request,
        ground, code, CodeRankControls.surface3, DynamicFileStructure.initialCursor,
        GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
        CheckedExecution.addressing, CheckedExecution.sourceContext, environment,
        Instrument.Context.site, Instrument.Context.index,
        nexpr_eval,
        Except.toOption]
  cases negative <;> cases cancel <;>
    exact .leaf (.cons (.ordinary (.rotation resolved metadata)) .nil)

#verify_clean target_expanded
#verify_clean plan

end FormalRV.CompilerExportTests.RotationCertificate
