import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport
import FormalRV.Compile.Lowering.Scoped.SourceReplayTransport
import FormalRV.Examples.CompilerExport.GeneratedCallContinuation
import FormalRV.Examples.CompilerExport.GeneratedFramedCalls

/-! Link generated caller-return histories to the actual retained wrapper/refresh target
suffix. Source and target calls are expanded independently; no returned address table or
replay derivation is supplied by the example. -/
namespace FormalRV.CompilerExportTests.GeneratedRetainedCallLink

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (idxVar)
open CallReturnFixture (source target)
open CallReturnCorrect (env context before)
open GeneratedCallEntry (cfg offset args)
open GeneratedCallContinuation (compiled initial rest)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def emitted := target.body.spine.drop 10

def candidate (n : Nat) := TargetDerivationProducer.certify target.gadgets 16 2
  (GeneratedCallFrames.context n) emitted

theorem decoded (n : Nat) : (candidate n).isSome = true := rfl

def certificate (n : Nat) := (candidate n).get (decoded n)

theorem compatible_check (n : Nat) : TargetReplayTransport.check cfg.code target.mergedDecls 16
    (DynamicPreparationMatch.spine (compiled n).tree)
    (DynamicPreparationMatch.spine (certificate n).tree) = true := by
  -- The kernel checks the complete computation; avoid repeated elaborator unification.
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

theorem compatible (n : Nat) :
    List.Forall₂ (TargetReplayTransport.Relates cfg.code target.mergedDecls)
      (DynamicPreparationMatch.spine (compiled n).tree)
      (DynamicPreparationMatch.spine (certificate n).tree) :=
  TargetReplayTransport.check_sound (compatible_check n)

/-- Remove explicit helper preparation inside the retained gadget table. -/
def withoutHelpers : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .seq a b => .seq (withoutHelpers a) (withoutHelpers b)
  | .stmt (.prepPlus _) => .skip
  | program => program

theorem missing_helpers_refused (n : Nat) :
    (TargetDerivationProducer.certify
      (target.gadgets.map fun g ↦ { g with gbody := withoutHelpers g.gbody }) 16 2
      (GeneratedCallFrames.context n) emitted).isSome = false := rfl

theorem insufficient_fuel_refused (n : Nat) :
    (TargetDerivationProducer.certify target.gadgets 16 1
      (GeneratedCallFrames.context n) emitted).isSome = false := rfl

/-- A valid-looking delivery still has to provide the correct magic-state species. -/
def wrongMagic : List GuardedTargetExecution.Action → List GuardedTargetExecution.Action
  | .atom (.preparation _ family band) :: tail =>
      .atom (.preparation .tState family band) :: tail
  | input => input

theorem wrong_magic_refused (n : Nat) :
    TargetReplayTransport.check cfg.code target.mergedDecls 16
      (DynamicPreparationMatch.spine (compiled n).tree)
      (wrongMagic (DynamicPreparationMatch.spine (certificate n).tree)) = false := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false))

#verify_clean missing_helpers_refused
#verify_clean insufficient_fuel_refused
#verify_clean wrong_magic_refused

#verify_clean decoded
#verify_clean compatible_check
#verify_clean compatible

end FormalRV.CompilerExportTests.GeneratedRetainedCallLink
