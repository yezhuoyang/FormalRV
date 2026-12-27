import FormalRV.Compile.Lowering.Walk.EnvironmentTransport
import FormalRV.Compile.Lowering.Walk.ProductionPredicate

/-!
# Exact decoding of a choice as two retained loops

This module constructs exact decoding of a choice as two complementary retained loops (`loop`, `program`,
`decoding`, and `then_decoding` with a continuation). The semantic proof uses the actual binder-extended
target environment (`selectedEnvironment`, `selected_spine`, `selected_equivalent`), then transports the
context back to the outer environment for the continuation (`correct`, `correct_then`). No decoded target tree
is a theorem premise.
-/

namespace FormalRV.Compile.ChoiceSyntax

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM
open TranslationValidation (Environment)
open HierarchicalLowering (Output SparseInvariant)
open LocalLowering (Config State)
open GuardedTargetExecution (Action)
open EnvironmentTransport (bind)

def loop (cfg : Config) (name : String) (bound : IdxExpr) (output : Output) : Prog :=
  .forRange name (.lit 0) bound (output.program cfg)

def loopTree (cfg : Config) (env : Environment) (name : String) (count : Nat)
    (output : Output) : Action :=
  .seq (GuardedTargetExecution.sequence
    ((List.range count).map (fun i ↦ output.tree cfg (bind env name i)))) .skip

def loopBudget (output : Output) : Nat := output.budget + 2

noncomputable def loop_decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (name : String) (bound : IdxExpr) (output : Output) :
    TargetComposition.Derivation gadgets (loopBudget output) fuel
      (LocalLowering.targetContext cfg env) (loop cfg name bound output).spine
      (loopTree cfg env name (env.eval bound) output) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ output.tree cfg (bind env name i))
  · intro i hi
    simpa only [LocalLowering.targetContext, EnvironmentTransport.bind,
      Environment.eval, nexpr_eval, Nat.zero_add]
      using! TargetContinuation.budget (output.decoding cfg (bind env name i) gadgets fuel) 1
  · exact .nil

def program (cfg : Config) (yesName noName : String) (guard : IdxExpr)
    (result : ChoiceLowering.Result) : Prog :=
  .seq (loop cfg yesName guard result.left.output)
    (loop cfg noName (.sub (.lit 1) guard) result.right.output)

def tree (cfg : Config) (env : Environment) (yesName noName : String) (guard : IdxExpr)
    (result : ChoiceLowering.Result) : Action :=
  TargetContinuation.attach (loopTree cfg env yesName (env.eval guard) result.left.output)
    (loopTree cfg env noName (1 - env.eval guard) result.right.output)

def budget (result : ChoiceLowering.Result) : Nat :=
  loopBudget result.left.output + loopBudget result.right.output

noncomputable def decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (yesName noName : String) (guard : IdxExpr) (result : ChoiceLowering.Result) :
    TargetComposition.Derivation gadgets (budget result) fuel (LocalLowering.targetContext cfg env)
      (program cfg yesName noName guard result).spine (tree cfg env yesName noName guard result) :=
  TargetContinuation.append (loop_decoding cfg env gadgets fuel yesName guard result.left.output)
    (loop_decoding cfg env gadgets fuel noName (.sub (.lit 1) guard) result.right.output)

def selectedEnvironment (env : Environment) (yesName noName : String) (selected : Bool) :=
  bind env (if selected then yesName else noName) 0

theorem selected_spine (cfg : Config) (env : Environment) (yesName noName : String)
    (guard : IdxExpr) (result : ChoiceLowering.Result) (selected : Bool)
    (count : env.eval guard = if selected then 1 else 0) :
    DynamicPreparationMatch.spine (tree cfg env yesName noName guard result) =
      DynamicPreparationMatch.spine
        (result.tree cfg (selectedEnvironment env yesName noName selected) selected) := by
  cases selected <;>
    simp [tree, count, loopTree, TargetContinuation.spine_attach, DynamicPreparationMatch.spine,
      GuardedTargetExecution.sequence, ChoiceLowering.Result.tree, selectedEnvironment]

theorem selected_equivalent (env : Environment) (yesName noName : String) (selected : Bool)
    (freshYes : (env.vars.lookup yesName).getD 0 = 0)
    (freshNo : (env.vars.lookup noName).getD 0 = 0) :
    EnvironmentTransport.Equivalent (selectedEnvironment env yesName noName selected) env := by
  cases selected
  · exact EnvironmentTransport.bind_equivalent env noName 0 freshNo
  · exact EnvironmentTransport.bind_equivalent env yesName 0 freshYes

theorem correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (predicate : FormalRV.Shor.Program.GateLang.GPred)
    (first second : QParamPPMAST) (before : List GuardedPreparationCursor.Cursor)
    (result : ChoiceLowering.Result) (yesName noName : String) (guard : IdxExpr)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : ChoiceLowering.lower cfg state first second = .ok result)
    (indexed : ProductionPredicate.lower predicate = some guard)
    (conditions : result.Conditions cfg env decls)
    (freshYes : (env.vars.lookup yesName).getD 0 = 0)
    (freshNo : (env.vars.lookup noName).getD 0 = 0)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx (.ite predicate first second))
      (DynamicPreparationMatch.spine (tree cfg env yesName noName guard result)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx (result.after state) c) ∧
      ContextHistory.Branches env state (result.after state) before after := by
  let chosen := selectedEnvironment env yesName noName (predicate.eval ctx.env ctx.aenv)
  have equivalent : EnvironmentTransport.Equivalent chosen env :=
    selected_equivalent env yesName noName _ freshYes freshNo
  have chosenConditions : result.Conditions cfg chosen decls := by
    constructor
    · intro item member
      exact (equivalent.conditions item.op).mpr (conditions.1 item member)
    · intro item member
      exact (equivalent.conditions item.op).mpr (conditions.2 item member)
  obtain ⟨after, replay, invariants, histories⟩ := ChoiceLowering.correct cfg chosen ctx decls
    gadgets fuel state predicate first second before result positive rounds accepted
    chosenConditions nonempty (fun c member ↦ equivalent.symm.sparse (valid c member))
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil before nonempty
  have count := ProductionPredicate.scope_sound (valid input member).exact.bindings.scope indexed
  refine ⟨after, ?_, fun c member ↦ equivalent.sparse (invariants c member),
    equivalent.branches histories⟩
  simpa only [selected_spine cfg env yesName noName guard result _ count] using! replay

def thenProgram (cfg : Config) (yesName noName : String) (guard : IdxExpr)
    (result : ChoiceLowering.Result × HierarchicalLowering.Result) : Prog :=
  .seq (program cfg yesName noName guard result.1) (result.2.output.program cfg)

def thenTree (cfg : Config) (env : Environment) (yesName noName : String) (guard : IdxExpr)
    (result : ChoiceLowering.Result × HierarchicalLowering.Result) : Action :=
  TargetContinuation.attach (tree cfg env yesName noName guard result.1)
    (result.2.output.tree cfg env)

def thenBudget (result : ChoiceLowering.Result × HierarchicalLowering.Result) : Nat :=
  budget result.1 + result.2.output.budget

noncomputable def then_decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (yesName noName : String) (guard : IdxExpr)
    (result : ChoiceLowering.Result × HierarchicalLowering.Result) :
    TargetComposition.Derivation gadgets (thenBudget result) fuel
      (LocalLowering.targetContext cfg env) (thenProgram cfg yesName noName guard result).spine
      (thenTree cfg env yesName noName guard result) :=
  TargetContinuation.append (decoding cfg env gadgets fuel yesName noName guard result.1)
    (result.2.output.decoding cfg env gadgets fuel)

theorem correct_then (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (predicate : FormalRV.Shor.Program.GateLang.GPred)
    (first second tail : QParamPPMAST) (before : List GuardedPreparationCursor.Cursor)
    (result : ChoiceLowering.Result × HierarchicalLowering.Result)
    (yesName noName : String) (guard : IdxExpr)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : ChoiceLowering.lowerThen cfg state first second tail = .ok result)
    (indexed : ProductionPredicate.lower predicate = some guard)
    (conditions : result.1.Conditions cfg env decls)
    (tailConditions : result.2.summary.Conditions cfg env decls)
    (freshYes : (env.vars.lookup yesName).getD 0 = 0)
    (freshNo : (env.vars.lookup noName).getD 0 = 0)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx (.app (.ite predicate first second) tail))
      (DynamicPreparationMatch.spine (thenTree cfg env yesName noName guard result)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.2.after c) ∧
      ContextHistory.Branches env state result.2.after before after := by
  obtain ⟨hc, ht⟩ := ChoiceLowering.then_inputs accepted
  obtain ⟨middle, choiceReplay, choiceValid, choiceHistory⟩ := correct cfg env ctx decls gadgets
    fuel state predicate first second before result.1 yesName noName guard positive rounds hc
    indexed conditions freshYes freshNo nonempty valid
  obtain ⟨after, tailReplay, tailValid, tailHistory⟩ := HierarchicalLowering.sparse_history cfg env
    ctx decls gadgets fuel (result.1.after state) tail middle result.2 positive rounds ht
    tailConditions (choiceReplay.nonempty nonempty) choiceValid
  refine ⟨after, ?_, tailValid, choiceHistory.trans tailHistory⟩
  simpa only [thenTree, TargetContinuation.spine_attach, SourceComposition.expansion,
    SourceExecution.expandBody] using! SparseReplay.Derivation.seq choiceReplay tailReplay

#verify_clean loop_decoding
#verify_clean decoding
#verify_clean selected_spine
#verify_clean selected_equivalent
#verify_clean correct
#verify_clean then_decoding
#verify_clean correct_then

end FormalRV.Compile.ChoiceSyntax
