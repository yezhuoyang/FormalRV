import FormalRV.Compile.ComparedProgramSyntax
import FormalRV.Examples.CompilerExport.GeneratedProgramFraming
import FormalRV.Examples.CompilerExport.GeneratedPrimitiveComparison

/-! Compare complete unmodified exported bodies containing runtime guards and retained loops.
Acceptance is computed once from syntax; the decoding and replay theorems quantify over
parameter values, including empty loops and untaken guards. -/
namespace FormalRV.CompilerExportTests.GeneratedControlComparison

open FormalRV.Compile FormalRV.QParamQEC.Syntax

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Rotation

open RotationContextFixture (source target)
open GeneratedPrimitiveComparison (cfg offset)

def lowered := ScopedProgramLowering.lower cfg [] offset 0 1 0 CallEntryState.empty []
  target.mergedDecls (source.progBody.getD .nop)

theorem lowered_ok : lowered.isSome = true := by decide +kernel

def compiled := lowered.get lowered_ok
def candidate := ComparedProgramSyntax.generate compiled.2 100 target.body.spine

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

noncomputable def comparison (ctx : TargetExecution.Context) :=
  certificate.comparison.construct cfg.code target.mergedDecls target.gadgets 0 ctx

theorem independently_decoded (ctx : TargetExecution.Context) :
    (TargetDerivationProducer.certify target.gadgets certificate.comparison.budget 0 ctx
      target.body.spine).isSome = true :=
  TargetDerivationComplete.accepted (comparison ctx).secondDecoding

def wrongSelector : List Prog := target.body.spine.map fun
  | .guard _ body => .guard [.bits .cRec ⟨.lit 1, .lit 3⟩ 0] body
  | p => p

theorem wrong_selector_refused :
    (BodySyntaxComparison.generate 100 (ScopedProgramFraming.relative compiled.2)
      wrongSelector).isSome = false := by decide +kernel

#verify_clean lowered_ok
#verify_clean accepted
#verify_clean independently_decoded
#verify_clean wrong_selector_refused

end Rotation

namespace LoopChoice

open LoopChoiceContinuationFixture (target)
open GeneratedScopedProgram (compiled source)
open ScopedEffectReentry (cfg)

def candidate := ComparedProgramSyntax.generate compiled.2 200 target.body.spine

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

noncomputable def comparison (env : TranslationValidation.Environment) :=
  certificate.construct GeneratedProgramFraming.names env target.gadgets 0

theorem independently_decoded (env : TranslationValidation.Environment) :
    (TargetDerivationProducer.certify target.gadgets certificate.comparison.budget 0
      (CallAtomicCorrespondence.context env ScopedEffectIterations.offset)
      target.body.spine).isSome = true :=
  TargetDerivationComplete.accepted (comparison env).decoding

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
      (comparison (ScopedLoopExit.environment n)).tree).isSome = true := by
  obtain ⟨_, replay, _⟩ := GeneratedScopedProgram.replay (ScopedLoopExit.environment n) [{}]
    (by simp) (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (ScopedLoopExit.initial_names n) fuel
  exact (certificate.replay GeneratedProgramFraming.names (ScopedLoopExit.environment n)
    target.gadgets 0 replay).accepted (by simp)

def wrongBound : List Prog := target.body.spine.map fun
  | .forRange name lo hi body => .forRange name lo (.add hi (.lit 1)) body
  | p => p

theorem changed_trip_count_refused :
    (BodySyntaxComparison.generate 200 (ScopedProgramFraming.relative compiled.2)
      wrongBound).isSome = false := by decide +kernel

#verify_clean accepted
#verify_clean independently_decoded
#verify_clean certified_from_empty
#verify_clean changed_trip_count_refused

end LoopChoice

end FormalRV.CompilerExportTests.GeneratedControlComparison
