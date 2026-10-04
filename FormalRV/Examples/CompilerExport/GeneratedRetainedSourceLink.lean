import FormalRV.Compile.Lowering.Scoped.SourceReplayTransport
import FormalRV.Examples.CompilerExport.GeneratedCallEntry

/-! The actual forwarding wrapper and a direct refresh call expand to context-equivalent
source leaves. The wrapper keeps its extra call-depth requirement. -/
namespace FormalRV.CompilerExportTests.GeneratedRetainedSourceLink

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (idxVar GExpr)
open CallReturnFixture (source)
open CallReturnCorrect (context)
open GeneratedCallEntry (args)

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def suffix : QParamPPMAST := match source.progBody with
  | some (.app _ (.app _ tail)) => tail
  | _ => .nop

def rest : QParamPPMAST := match suffix with
  | .app _ tail => tail
  | _ => .nop

theorem related (n : Nat) : SourceExpansionTransport.Relates
    (SourceExecution.expand source.gadgets 1 (context n)
      (.app (.call "refresh" args (.gen (.var idxVar))) rest))
    (SourceExecution.expand source.gadgets 2 (context n) suffix) := by
  repeat' first
    | apply SourceExpansionTransport.Relates.seq
    | apply SourceExpansionTransport.Relates.guard
    | apply SourceExpansionTransport.Relates.leaf
  all_goals refine ⟨?_, rfl, ?_⟩
  all_goals first
    | (intro name
       cases ha : ("a" == name) <;> cases hr : ("r" == name) <;>
         simp [SourceScope.scalar, List.find?, context, args, Instrument.Context.called,
           Instrument.Context.index, nexpr_eval, ha, hr])
    | (funext i; simp [Instrument.Context.called, Instrument.mapAt,
        Instrument.Context.index, nexpr_eval, context, idxVar])

#verify_clean related

end FormalRV.CompilerExportTests.GeneratedRetainedSourceLink
