import FormalRV.Examples.CompilerExport.CorpusParametricBounds
import FormalRV.Compile.Validation.ValidatedAdaptive
import FormalRV.Compile.Lowering.Resources.ResourceComposition

/-! Local surgery obligations for the actual parametric loop in the example corpus. -/
namespace FormalRV.CompilerExportTests.CorpusParametricSurgery

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sourceBody : FormalRV.QParamPPM.QParamPPMAST :=
  match CorpusLoopMerge.source.progBody with
  | some (.forRange _ _ _ body) => body
  | _ => .nop

def targetBody : Prog :=
  match CorpusLoopMerge.target.body with
  | .forRange _ _ _ body => body
  | _ => .skip

def code : CodeBlock := CorpusLoopMerge.target.codes[0]

def environment (count base trip : Nat) : Environment :=
  { vars := [("i", trip), ("n", count), ("base", base)] }

theorem local_checked (count base trip : Nat) (positive : 0 < count) :
    ValidatedAdaptive.checkAdaptive code CorpusLoopMerge.target.mergedDecls
      (environment count base trip) sourceBody targetBody = true := by
  have differentParents :
      (("LogicData", base + count + trip) == ("LogicData", base + trip)) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have := congrArg Prod.snd h
    omega
  have difference : base - (base + count) = 0 := by omega
  have nonzero : 1 - count = 0 := by omega
  simp [ValidatedAdaptive.checkAdaptive, ValidatedAdaptive.readSource,
    ValidatedAdaptive.sourceSpine, ValidatedAdaptive.readTarget,
    sourceBody, targetBody, code, CorpusLoopMerge.source, CorpusLoopMerge.target,
    Prog.spine, readPrefix, Protocol.check, Protocol.Valid, Protocol.matchesSource,
    Protocol.checkSelector, ValidatedAdaptive.sameRecord, ValidatedAdaptive.recordIndex,
    Environment.eval, environment, nexpr_eval, sourceTarget, sourceFactor,
    groundTarget, groundFactor, factorsCommute, parents, Band.at, disjoint,
    differentParents, difference, nonzero, List.lookup, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop]
  <;> omega

def unit : ValidatedAdaptive.TargetUnit :=
  (ValidatedAdaptive.readTarget targetBody).get (by decide)

theorem recognized : ValidatedAdaptive.readTarget targetBody = some unit := by rfl

def physicalBands (count base trip : Nat) : List (Nat × Nat) :=
  (DynamicFileScope.collect [.measurement (environment count base trip) unit.protocol]).physical

theorem physical_bands (count base trip : Nat) (positive : 0 < count) :
    physicalBands count base trip =
      [(trip * 55, trip * 55 + 1), (trip * 55 + 1, trip * 55 + 7),
        (trip * 55 + 7, trip * 55 + 55)] := by
  have difference : base - (base + count) = 0 := by omega
  have nonzero : 1 - count = 0 := by omega
  simp [physicalBands, DynamicFileScope.collect, unit, ValidatedAdaptive.readTarget,
    targetBody, CorpusLoopMerge.target, Prog.spine, readPrefix,
    Band.at, Environment.eval, environment, nexpr_eval, List.lookup, difference, nonzero]
  <;> omega

/-- Every emitted helper, check, and extraction band is bounded and disjoint across all trips. -/
theorem loop_physical_checked (count base : Nat) (positive : 0 < count) :
    DynamicFileScope.checkBands (count * 55)
      ((List.range count).flatMap (physicalBands count base)) = true := by
  change DynamicFileScope.checkBands (count * 55)
    ((List.range count).flatMap fun i ↦ physicalBands count base i) = true
  have h := ResourceComposition.schedule_check 0 55 count
    (fun _ ↦ [(0, 1), (1, 7), (7, 55)]) (fun _ _ ↦ by
      change DynamicFileScope.checkBands 55 [(0, 1), (1, 7), (7, 55)] = true
      decide)
  simpa [ResourceComposition.schedule, ResourcePitch.band,
    fun i ↦ physical_bands count base i positive] using! h

/-- Deleting the explicit helper preparation is rejected at every parameter valuation. -/
theorem missing_plus_refused (count base trip : Nat) :
    ValidatedAdaptive.checkAdaptive code CorpusLoopMerge.target.mergedDecls
      (environment count base trip) sourceBody
      ((unit.protocol.instructions.eraseIdx 1 ++
        [Prog.stmt (.condFrame [unit.selector] unit.frame)]).foldr Prog.seq .skip) = false := by
  rfl

#verify_clean recognized
#verify_clean physical_bands
#verify_clean loop_physical_checked
#verify_clean missing_plus_refused
#verify_clean local_checked

end FormalRV.CompilerExportTests.CorpusParametricSurgery
