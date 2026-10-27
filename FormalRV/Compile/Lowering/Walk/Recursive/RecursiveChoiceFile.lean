import FormalRV.Compile.Lowering.Walk.Recursive.RecursiveChoiceCorrect
import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringScope

/-!
# Declarations and header for recursive choices

This module generates the declarations and header of the file for recursive choices (`Result.file`,
`generated_header`). Summaries include every compiled arm, while execution histories include only the selected
writes; `Output.conditions_iff`, `generated_conditions` and `correct_generated` relate the generated
conditions to the output. This is the file construction layer; it does not prove the whole-file resource and
scope checker in general.
-/

namespace FormalRV.Compile.RecursiveChoice

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State InputHeader OperandConditions)

def Result.file (cfg : Config) (source : SourceFile) (width : IdxExpr) (result : Result) : File :=
  { result.summary.file cfg source width with body := result.output.program cfg }

theorem Output.conditions_iff (output : Output) : output.Conditions cfg env decls ↔
    ∀ item ∈ output.items, LocalLowering.LocalConditions cfg env decls item.op := by
  induction output with
  | guard band body bodyIH => exact bodyIH
  | «local» result => rfl
  | seq first second firstIH secondIH | choice serial guard first second firstIH secondIH =>
      simp only [Output.Conditions, Output.items, firstIH, secondIH, List.mem_append,
        or_imp, forall_and]

theorem generated_conditions (cfg : Config) (env : Environment) (result : Result)
    (operands : ∀ item ∈ result.output.items, OperandConditions cfg env item.op) :
    result.output.Conditions cfg env (result.summary.declarations cfg) :=
  result.output.conditions_iff.mpr
    (LocalLowering.generated_conditions cfg env result.summary operands)

theorem generated_header (cfg : Config) (source : SourceFile) (env : Environment)
    (width : IdxExpr) (result : Result) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (indexed : sourceWidth.eval env.vars env.arrays = env.eval width) :
    ValidationTraversal.validateHeader source (result.file cfg source width) env =
      .ok ⟨cfg.code, program, env.eval width, env.eval result.after.bindings.next⟩ :=
  LocalLowering.generated_header cfg source env width result.summary input body size indexed

theorem correct_generated (cfg : Config) (state : State) (serial : Nat) (source : QParamPPMAST)
    (result : Result) (accepted : lower cfg state serial source = .ok result)
    (env : Environment) (ctx : Instrument.Context) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (before : List GuardedPreparationCursor.Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (operands : ∀ item ∈ result.output.items, OperandConditions cfg env item.op)
    (fresh : ChoiceSpine.Fresh env) (nonempty : before ≠ [])
    (valid : ∀ c ∈ before, HierarchicalLowering.SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code (result.summary.declarations cfg) before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, HierarchicalLowering.SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after :=
  correct cfg state serial source result accepted env ctx (result.summary.declarations cfg)
    gadgets fuel before positive rounds (generated_conditions cfg env result operands)
    fresh nonempty valid

#verify_clean Output.conditions_iff
#verify_clean generated_conditions
#verify_clean generated_header
#verify_clean correct_generated

end FormalRV.Compile.RecursiveChoice
