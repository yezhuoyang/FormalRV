import FormalRV.Compile.Execution.Guarded.GuardedTargetExecution
import FormalRV.Compile.Execution.SourceExecution

/-!
# File-scope checks for retained guards

This module checks file scope for retained guards (`check`). Headers are shared with the existing validator
(`headers`); all statically reserved protocol bands are audited across both runtime outcomes (`collect`,
`checkBands`, `checkBands_sound`, `bands`). Source data references use independently expanded source
contexts and the declared source width (`sourceBounds`).
-/

namespace FormalRV.Compile.DynamicFileScope

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation

def dataFactor (width : Nat) (ctx : Instrument.Context) (factor : PFactorS) : Bool :=
  match factor.reg with
  | .anc => true
  | .q => match ctx.site .q factor.qubit with
    | .ok wire => decide (wire < width)
    | .error _ => false

def sourceBounds (width : Nat) : SourceExecution.Action → Bool
  | .skip => true
  | .seq first second => sourceBounds width first && sourceBounds width second
  | .guard _ _ body => sourceBounds width body
  | .guardNot _ _ body => sourceBounds width body
  | .leaf ctx (.meas qubit _) => dataFactor width ctx ⟨qubit, .z, .q⟩
  | .leaf ctx (.measP factors _) | .leaf ctx (.frameP factors)
    | .leaf ctx (.ppmRot _ factors _ _ _ _ _ _) =>
      factors.all (dataFactor width ctx)
  | .leaf _ (.prepMagic _ _) => true
  | _ => false

structure Bands where
  physical : List TargetExecution.Pair := []
  records : List TargetExecution.Pair := []
  syndrome : List TargetExecution.Pair := []
  logical : List TargetExecution.Pair := []

def collect : List TargetExecution.Action → Bands
  | [] => {}
  | .measurement env protocol :: rest =>
      let tail := collect rest
      { tail with
        physical := protocol.allocatedData.at env :: protocol.allocatedChecks.at env ::
          protocol.extraction.eanc.toList.map (fun band ↦ band.at env) ++ tail.physical
        records := protocol.merged.mout.at env :: tail.records
        syndrome := protocol.extraction.edst.at env :: tail.syndrome }
  | .rotation request :: rest =>
      let tail := collect rest
      { tail with
        physical := request.ancilla :: tail.physical
        records := request.records :: tail.records }
  | .preparation _ _ band :: rest =>
      let tail := collect rest
      { tail with logical := band :: tail.logical }
  | _ :: rest => collect rest

def checkBands (width : Nat) (bands : List TargetExecution.Pair) : Bool :=
  decide ((∀ band ∈ bands, band.1 ≤ band.2 ∧ band.2 ≤ width) ∧ bands.Pairwise disjoint)

theorem checkBands_sound (h : checkBands width bands = true) :
    (∀ band ∈ bands, band.1 ≤ band.2 ∧ band.2 ≤ width) ∧ bands.Pairwise disjoint :=
  of_decide_eq_true h

def check (source : SourceFile) (target : File) (env : Environment)
    (program : SourceExecution.Action) (tree : GuardedTargetExecution.Action) : Bool :=
  match ValidationTraversal.validateHeader source target env, target.progC, target.progAnc with
  | .ok header, some classical, some physical =>
      let bands := collect (GuardedTargetExecution.atoms tree)
      sourceBounds header.sourceWidth program &&
        checkBands (env.eval physical) (env.usedAncilla ++ bands.physical) &&
        checkBands (env.eval classical) (env.usedRecord ++ bands.records) &&
        checkBands (env.eval classical) (env.usedSyndrome ++ bands.syndrome) &&
        checkBands header.logicalAncillas bands.logical
  | _, _, _ => false

theorem headers (h : check source target env program tree = true) :
    (ValidationTraversal.validateHeader source target env).isOk = true := by
  cases hh : ValidationTraversal.validateHeader source target env <;>
    simp [check, hh, Except.isOk, Except.toBool] at h ⊢

theorem bands (h : check source target env program tree = true)
    (hh : ValidationTraversal.validateHeader source target env = .ok header)
    (hc : target.progC = some classical) (hp : target.progAnc = some physical) :
    sourceBounds header.sourceWidth program = true ∧
      checkBands (env.eval physical)
        (env.usedAncilla ++ (collect (GuardedTargetExecution.atoms tree)).physical) = true ∧
      checkBands (env.eval classical)
        (env.usedRecord ++ (collect (GuardedTargetExecution.atoms tree)).records) = true ∧
      checkBands (env.eval classical)
        (env.usedSyndrome ++ (collect (GuardedTargetExecution.atoms tree)).syndrome) = true ∧
      checkBands header.logicalAncillas
        (collect (GuardedTargetExecution.atoms tree)).logical = true := by
  simpa only [check, hh, hc, hp, Bool.and_eq_true, and_assoc] using! h

#verify_clean checkBands_sound
#verify_clean check
#verify_clean headers
#verify_clean bands

end FormalRV.Compile.DynamicFileScope
