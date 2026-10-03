import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25LocalMemory
import FormalRV.QParamSpecSys.MaterializeInversion

/-! Recover the exact named callee expansion from the saved whole-component source proof.
The following decoder is retained in the enclosing program, rather than included in its callee. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25LocalSource
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def gadget : SysGadget := program.gadgets[0]'(by decide +kernel)
def decoder : SysOp := tailOps[0]'(by decide +kernel)
def args : List FormalRV.QEC.Parametric.IdxExpr := [.lit 0, .lit 0, .lit 0]
def callTime : Time := ⟨.lit 0, .ns⟩

theorem found : program.gadgets.find? (fun g ↦ g.name == "surfaceRound") = some gadget := by rfl

theorem root_shape : program.body = .seq (.call "surfaceRound" args callTime) (.op decoder) := by
  rfl

theorem tail_shape : tailOps = [instantiateOp program.witness 0 decoder] := by rfl

theorem source : Expands program.gadgets program.witness
    (gadget.formals.zip (args.map (FormalRV.QEC.Parametric.IdxExpr.eval program.env)))
    ["surfaceRound"] 0 gadget.body bodyOps := by
  have full : Expands program.gadgets program.witness [] [] 0 program.body
      (bodyOps ++ [instantiateOp program.witness 0 decoder]) := by
    rw [← tail_shape, ← partition]
    exact Surface25Trace.source
  rw [root_shape] at full
  exact MaterializeInversion.call_before_op full found

#verify_clean found
#verify_clean root_shape
#verify_clean tail_shape
#verify_clean source
end FormalRV.Audit.SystemPaperInputs.Surface25LocalSource
