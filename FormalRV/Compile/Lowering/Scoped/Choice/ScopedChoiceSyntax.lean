import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceLowering
import FormalRV.Compile.Lowering.Scoped.ScopedEnvironment

/-!
# Syntax and decoding of scoped parameter choices

This module gives the exact scoped parameter-choice syntax, which retains two complementary one-trip loops
(`loop`, `loopTree`, `program`, `tree`, `budget`, `decoding`). `selected_spine` and `correct` show that replay
uses their actual binder-extended environments and restores the caller context, and `thenProgram`, `thenTree`,
`then_decoding`, `then_expands` and `correct_then` do the same for a choice followed by a tail.
-/

namespace FormalRV.Compile.ScopedChoiceSyntax

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedChoiceLowering (Result ThenResult)
open ScopedSparseReplay (Invariant)

def loop (instructions : List Prog) (name : String) (bound : IdxExpr) : Prog :=
  .forRange name (.lit 0) bound (ScopedControlLowering.pack instructions)

def loopTree (d : ScopedControlLowering.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (name : String) (count : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map
    (fun i ↦ d.tree offset above (EnvironmentTransport.bind env name i)))) .skip

noncomputable def loop_decoding
    (d : ScopedControlLowering.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (name : String) (bound : IdxExpr) :
    TargetComposition.Derivation gadgets (d.budget + 2) fuel (CheckedExecution.targetContext env)
      (loop (output.instructions.map (ProgramRelocation.program offset above)) name bound).spine
      (loopTree d offset above env name (env.eval bound)) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ d.tree offset above (EnvironmentTransport.bind env name i))
  · intro i member
    have receipt := d.decoding offset above (EnvironmentTransport.bind env name i) gadgets fuel
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    simpa only [CheckedExecution.targetContext, EnvironmentTransport.bind,
      Environment.eval, nexpr_eval, Nat.zero_add]
      using! TargetContinuation.budget receipt 1
  · exact .nil

def program (result : Result cfg depth before first second) (yesName noName : String)
    (guard : IdxExpr) : Prog :=
  .seq (loop result.left.instructions yesName guard)
    (loop result.right.instructions noName (.sub (.lit 1) guard))

def tree (result : Result cfg depth before first second) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) (yesName noName : String) (guard : IdxExpr) :=
  TargetContinuation.attach
    (loopTree result.leftProof offset above env yesName (env.eval guard))
    (loopTree result.rightProof offset above env noName (1 - env.eval guard))

def budget (result : Result cfg depth before first second) : Nat :=
  (result.leftProof.budget + 2) + (result.rightProof.budget + 2)

noncomputable def decoding (result : Result cfg depth before first second)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (yesName noName : String) (guard : IdxExpr) :
    TargetComposition.Derivation gadgets (budget result) fuel (CheckedExecution.targetContext env)
      (ProgramRelocation.program offset above (program result yesName noName guard)).spine
      (tree result offset above env yesName noName guard) := by
  simpa only [program, loop, ProgramRelocation.program, ScopedControlLowering.pack_move,
    Prog.spine, List.singleton_append] using!
    TargetContinuation.append
      (loop_decoding result.leftProof offset above env gadgets fuel yesName guard)
      (loop_decoding result.rightProof offset above env gadgets fuel noName (.sub (.lit 1) guard))

theorem selected_spine (result : Result cfg depth before first second)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (yesName noName : String) (guard : IdxExpr) (selected : Bool)
    (count : env.eval guard = if selected then 1 else 0) :
    DynamicPreparationMatch.spine (tree result offset above env yesName noName guard) =
      DynamicPreparationMatch.spine (result.tree offset above
        (ChoiceSyntax.selectedEnvironment env yesName noName selected) selected) := by
  cases selected <;> simp [tree, count, loopTree, TargetContinuation.spine_attach,
    DynamicPreparationMatch.spine, GuardedTargetExecution.sequence, Result.tree,
    ChoiceSyntax.selectedEnvironment]

theorem correct (result : Result cfg depth before first second)
    (predicate : FormalRV.Shor.Program.GateLang.GPred) (yesName noName : String) (guard : IdxExpr)
    (indexed : ProductionPredicate.lower predicate = some guard)
    (freshYes : (env.vars.lookup yesName).getD 0 = 0)
    (freshNo : (env.vars.lookup noName).getD 0 = 0)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx (.ite predicate first second))
      (DynamicPreparationMatch.spine (tree result offset above env yesName noName guard)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx result.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset result.after c) := by
  let chosen := ChoiceSyntax.selectedEnvironment env yesName noName
    (predicate.eval ctx.env ctx.aenv)
  have equivalent : EnvironmentTransport.Equivalent chosen env :=
    ChoiceSyntax.selected_equivalent env yesName noName _ freshYes freshNo
  have chosenConditions : result.Conditions chosen offset above decls :=
    ⟨(equivalent.scoped_conditions result.leftProof).mpr conditions.1,
      (equivalent.scoped_conditions result.rightProof).mpr conditions.2⟩
  obtain ⟨after, replay, validAfter, floorsAfter⟩ := result.correct predicate cursors nonempty
    (fun c member ↦ equivalent.symm.scoped_sparse (valid c member))
    (fun c member ↦ equivalent.symm.scoped_resources (floors c member))
    (equivalent.symm.allocated allocated) (equivalent.symm.imports imports)
    fresh data positive rounds chosenConditions (gadgets := gadgets) (fuel := fuel)
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil cursors nonempty
  have count := ProductionPredicate.scope_sound (valid input member).exact.scope indexed
  refine ⟨after, ?_, fun c member ↦ equivalent.scoped_sparse (validAfter c member),
    fun c member ↦ equivalent.scoped_resources (floorsAfter c member)⟩
  simpa only [selected_spine result offset above env yesName noName guard _ count] using! replay

def thenProgram (result : ThenResult cfg depth before first second tail)
    (yesName noName : String) (guard : IdxExpr) : Prog :=
  .seq (program result.choice yesName noName guard)
    (ScopedControlLowering.pack result.ending.instructions)

def thenTree (result : ThenResult cfg depth before first second tail)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (yesName noName : String) (guard : IdxExpr) :=
  TargetContinuation.attach (tree result.choice offset above env yesName noName guard)
    (result.tailProof.tree offset above env)

def thenBudget (result : ThenResult cfg depth before first second tail) : Nat :=
  budget result.choice + result.tailProof.budget

noncomputable def then_decoding (result : ThenResult cfg depth before first second tail)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (yesName noName : String) (guard : IdxExpr) :
    TargetComposition.Derivation gadgets (thenBudget result) fuel
      (CheckedExecution.targetContext env)
      (ProgramRelocation.program offset above (thenProgram result yesName noName guard)).spine
      (thenTree result offset above env yesName noName guard) := by
  have ending := result.tailProof.decoding offset above env gadgets fuel
  simpa only [thenProgram, ProgramRelocation.program, Prog.spine, ScopedControlLowering.pack_move,
    ScopedControlLowering.pack_spine, ScopedControlLowering.normalized ending] using!
    TargetContinuation.append (decoding result.choice offset above env gadgets fuel
      yesName noName guard) ending

theorem then_expands (result : ThenResult cfg depth before first second tail)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (budget fuel : Nat) (yesName noName : String) (guard : IdxExpr)
    (enough : thenBudget result ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (ProgramRelocation.program offset above (thenProgram result yesName noName guard)).spine =
        .ok (thenTree result offset above env yesName noName guard) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (then_decoding result offset above env gadgets 0 yesName noName guard).expands

theorem correct_then (result : ThenResult cfg depth before first second tail)
    (predicate : FormalRV.Shor.Program.GateLang.GPred) (yesName noName : String) (guard : IdxExpr)
    (indexed : ProductionPredicate.lower predicate = some guard)
    (freshYes : (env.vars.lookup yesName).getD 0 = 0)
    (freshNo : (env.vars.lookup noName).getD 0 = 0)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.choice.Conditions env offset above decls)
    (tailConditions : result.tailProof.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx (.app (.ite predicate first second) tail))
      (DynamicPreparationMatch.spine
        (thenTree result offset above env yesName noName guard)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx result.ending.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset result.ending.after c) := by
  obtain ⟨middle, choiceReplay, choiceValid, choiceFloors⟩ := correct result.choice predicate
    yesName noName guard indexed freshYes freshNo cursors nonempty valid floors allocated imports
    fresh data positive rounds conditions (gadgets := gadgets) (fuel := fuel)
  obtain ⟨after, tailReplay, tailValid, tailFloors⟩ := ScopedSparseReplay.correct result.tailProof
    middle (choiceReplay.nonempty nonempty) choiceValid choiceFloors
    (result.choice.allocated allocated) (result.choice.imports imports fresh) fresh data
    positive rounds tailConditions (gadgets := gadgets) (fuel := fuel)
  refine ⟨after, ?_, tailValid, tailFloors⟩
  simpa only [thenTree, TargetContinuation.spine_attach, SourceComposition.expansion,
    SourceExecution.expandBody] using! SparseReplay.Derivation.seq choiceReplay tailReplay

#verify_clean loop_decoding
#verify_clean decoding
#verify_clean selected_spine
#verify_clean correct
#verify_clean then_decoding
#verify_clean then_expands
#verify_clean correct_then

end FormalRV.Compile.ScopedChoiceSyntax
