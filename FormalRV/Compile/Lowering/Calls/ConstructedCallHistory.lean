import FormalRV.Compile.Lowering.Walk.LoweringHistory
import FormalRV.Compile.Lowering.Calls.CallReturnContext

/-!
# History inputs of the call-return theorem from accepted callee lowering

This module constructs the history inputs of the call-return theorem from accepted callee lowering:
`HistoryReceipt.returned` and `returning_history` build callee execution, emitted local syntax and caller
export tracking together, packaged as `ReturnReceipt` with `returnState` and `returnCursor`. It covers the
accepted local, sequence, guard and embedding fragment, uniformly in arguments and caller allocation bases,
with the callee syntax decoded at its local frame. General retained-call syntax and arbitrary loop or
parameter-choice callee lowering remain separate obligations. The declarations live in the namespace
`HierarchicalLowering`.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State Invariant)
open GuardedPreparationCursor (Cursor)

def returnState (caller : CompilerContext.State) (args : List (String × IdxExpr))
    (recordBase : IdxExpr) (result : Result) : CompilerContext.State :=
  CallReturnContext.state caller args recordBase result.after.bindings.next
    result.after.bindings.ports result.after.bindings.records

def returnCursor (caller : Cursor) (env : Environment) (args : List (String × IdxExpr))
    (recordBase : IdxExpr) (result : Result) (history : ContextHistory.History) : Cursor :=
  CallReturnContext.cursor caller env args recordBase result.after.bindings.next
    (SymbolicPorts.history history.ports) history.records

theorem HistoryReceipt.returned
    (receipt : HistoryReceipt cfg (CallSubstitution.bind env args) ctx decls gadgets fuel
      state program before result)
    (empty : state.bindings = {})
    (families : ∀ input ∈ before, input.family = caller.family)
    (callerValid : CompilerContext.Invariant env callerCtx callerBase callerState caller)
    (output : Cursor) (member : output ∈ receipt.after) (recordBase : IdxExpr) :
    ∃ input ∈ before, ∃ history,
      ContextHistory.Relates (CallSubstitution.bind env args) state result.after input output
        history ∧
      CompilerContext.Invariant env callerCtx callerBase
        (returnState callerState args recordBase result)
        (returnCursor caller env args recordBase result history) := by
  obtain ⟨input, inputMember, history, related⟩ := receipt.histories output member
  refine ⟨input, inputMember, history, related, ?_⟩
  have portShape : history.ports.map Prod.fst = result.after.bindings.ports := by
    simpa only [empty, List.append_nil] using! related.ports.symm
  have recordShape : history.records.map Prod.fst = result.after.bindings.records := by
    simpa only [empty, List.append_nil] using! related.records.symm
  have preserved := CallReturnContext.preservation env callerCtx callerBase callerState caller
    callerValid args recordBase result.after.bindings.next history.ports history.records
    (by simpa only [families input inputMember] using! related.valid.ports)
    related.valid.records
  simpa only [portShape, recordShape] using! preserved

structure ReturnReceipt (cfg : Config) (env : Environment) (args : List (String × IdxExpr))
    (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (fuel : Nat) (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (callerCtx : Instrument.Context) (callerBase : IdxExpr) (callerState : CompilerContext.State)
    (caller : Cursor) (recordBase : IdxExpr)
    extends HistoryReceipt cfg (CallSubstitution.bind env args) ctx decls gadgets fuel
      state program before result where
  targetProof : TargetComposition.Derivation targetGadgets result.output.budget fuel
    (LocalLowering.targetContext cfg (CallSubstitution.bind env args))
    (result.output.program cfg).spine (result.output.tree cfg (CallSubstitution.bind env args))
  returned : ∀ output ∈ after, ∃ input ∈ before, ∃ history,
    ContextHistory.Relates (CallSubstitution.bind env args) state result.after input output
      history ∧
    CompilerContext.Invariant env callerCtx callerBase
      (returnState callerState args recordBase result)
      (returnCursor caller env args recordBase result history)

/-- Construct callee execution, emitted local syntax and caller export tracking together.
Only entry invariants, accepted source lowering and local operand/code conditions are inputs. -/
noncomputable def returning_history (cfg : Config) (env : Environment)
    (args : List (String × IdxExpr)) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv)
    (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (callerCtx : Instrument.Context) (callerBase : IdxExpr) (callerState : CompilerContext.State)
    (caller : Cursor) (recordBase : IdxExpr)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg (CallSubstitution.bind env args) decls)
    (valid : ∀ c ∈ before, Invariant cfg (CallSubstitution.bind env args) ctx state c)
    (empty : state.bindings = {}) (family : cfg.ancillaFamily = caller.family)
    (callerValid : CompilerContext.Invariant env callerCtx callerBase callerState caller) :
    ReturnReceipt cfg env args ctx decls gadgets targetGadgets fuel state program before result
      callerCtx callerBase callerState caller recordBase := by
  let receipt := lower_history cfg (CallSubstitution.bind env args) ctx decls gadgets fuel
    state program before result positive rounds accepted conditions valid
  exact ⟨receipt, result.output.decoding cfg (CallSubstitution.bind env args) targetGadgets fuel,
    fun output member ↦ receipt.returned empty
      (fun input member ↦ (valid input member).family.trans family) callerValid
      output member recordBase⟩

#verify_clean HistoryReceipt.returned
#verify_clean returning_history

end FormalRV.Compile.HierarchicalLowering
