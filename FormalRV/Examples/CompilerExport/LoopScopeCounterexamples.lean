import FormalRV.Examples.CompilerExport.BinderCaptureSnapshot
import FormalRV.Examples.CompilerExport.LoopCarrySnapshot
import FormalRV.Compile.Lowering.Scoped.ScopedFactors

/-! Frozen actual pre-fix compiler outputs. Both are negative fixtures: regenerating them with
the repaired compiler must refuse. The source cursor and emitted factor disagree concretely. -/
namespace FormalRV.CompilerExportTests.LoopScopeCounterexamples

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation GuardedPreparationCursor

def loopBody (target : File) : Prog :=
  match target.body.spine.reverse.head? with
  | some (.forRange _ _ _ body) => body
  | _ => .skip

namespace Capture
open BinderCaptureSnapshot

def code : CodeBlock := target.codes[0]
def protocol : Protocol := ((readPrefix (loopBody target).spine).get (by decide)).1
def cursor : Cursor := (({} : Cursor).prepare true .tState 0).prepare true .yState 1
def context : Instrument.Context := { env := [("i", 0), ("i", 1)] }
def environment : Environment := { vars := context.env }
def body : QParamPPMAST := match source.progBody with
  | some (.app _ (.app _ (.forRange _ _ _ b))) => b
  | _ => .nop
def operands : List PFactorS := match body with | .measP fs _ => fs | _ => []

theorem source_port : cursor.addressing.ancilla 0 = some ("LogicalAncilla", 0, 0) := by
  decide +kernel

theorem emitted_port : groundTarget environment protocol.target =
    [("LogicalAncilla", 1, 0, .z)] := by decide +kernel

theorem wrong : ExecutionMatch.groundSource code cursor.addressing context operands ≠
    some (groundTarget environment protocol.target) := by decide +kernel

theorem no_match (before after : ExecutionSimulation.Records) :
    ¬ExecutionMatch.Atom code target.mergedDecls cursor.addressing before
      (.leaf context body) (.measurement environment protocol) after := by
  intro h
  cases h with
  | measP _ grounded _ => exact wrong grounded

#verify_clean source_port
#verify_clean emitted_port
#verify_clean wrong
#verify_clean no_match
end Capture

namespace Carry
open LoopCarrySnapshot

def code : CodeBlock := target.codes[0]
def protocol : Protocol := ((readPrefix (loopBody target).spine).get (by decide)).1
def cursor : Cursor := (({} : Cursor).prepare true .tState 0).prepare true .yState 0
def context : Instrument.Context := { env := [("i", 1)] }
def environment : Environment := { vars := context.env }
def body : QParamPPMAST := match source.progBody with
  | some (.app _ (.forRange _ _ _ (.app b _))) => b
  | _ => .nop
def operands : List PFactorS := match body with | .measP fs _ => fs | _ => []

theorem source_port : cursor.addressing.ancilla 0 = some ("LogicalAncilla", 1, 0) := by
  decide +kernel

theorem emitted_port : groundTarget environment protocol.target =
    [("LogicalAncilla", 0, 0, .z)] := by decide +kernel

theorem wrong : ExecutionMatch.groundSource code cursor.addressing context operands ≠
    some (groundTarget environment protocol.target) := by decide +kernel

theorem no_match (before after : ExecutionSimulation.Records) :
    ¬ExecutionMatch.Atom code target.mergedDecls cursor.addressing before
      (.leaf context body) (.measurement environment protocol) after := by
  intro h
  cases h with
  | measP _ grounded _ => exact wrong grounded

#verify_clean source_port
#verify_clean emitted_port
#verify_clean wrong
#verify_clean no_match
end Carry

end FormalRV.CompilerExportTests.LoopScopeCounterexamples
