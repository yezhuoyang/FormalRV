import FormalRV.Compile.Lowering.Calls.ConstructedCallHistory
import FormalRV.Compile.Lowering.Walk.SparseLoweringHistory
import FormalRV.Examples.CompilerExport.CallReturnCorrect
import FormalRV.Examples.CompilerExport.RotationContext
import FormalRV.Examples.CompilerExport.SparseHierarchy

/-! Relative histories constructed from actual exported source bodies. The refresh gadget's
printed local body is compared with its actual OCaml gadget; this is not raw AST equality.
No handwritten callee write history is supplied. The rotation/guard regression also covers
the skipped preparation path. -/
namespace FormalRV.CompilerExportTests.ConstructedHistory

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open FormalRV.QEC.Parametric (IdxExpr)
open HierarchicalLowering
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def cfg : LocalLowering.Config := { code := CallReturnCorrect.code }
def body := CallReturnFixture.source.gadgets[0].body
def result := (lower cfg {} body).toOption.getD ⟨{}, .local ⟨{}, []⟩⟩
def environment (i : Nat) := CallSubstitution.bind (CallReturnCorrect.env i) CallReturnCorrect.args
def context (i : Nat) := CheckedExecution.sourceContext (environment i)

theorem lowered : lower cfg {} body = .ok result := rfl

/-- The production printer folds constant allocation expressions in the reference output. -/
theorem emitted_surface :
    (result.output.program cfg).spine.flatMap (ArtifactSurface.program 0) =
      CallReturnFixture.target.gadgets[0].gbody.spine.flatMap (ArtifactSurface.program 0) := by
  decide +kernel

theorem entry (i : Nat) : LocalLowering.Invariant cfg (environment i) (context i) {} {} := by
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    simp [context, CheckedExecution.sourceContext, environment, CallSubstitution.bind,
      CallReturnCorrect.env, CallReturnCorrect.args, Environment.eval, nexpr_eval,
      List.lookup, List.find?, BEq.comm]
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  · intro wire; rfl
  · intro pair member; simp at member
  · intro pair member; simp [environment, CallSubstitution.bind, CallReturnCorrect.env] at member
  · intro pair member; simp [environment, CallSubstitution.bind, CallReturnCorrect.env] at member
  · intro pair member; simp [environment, CallSubstitution.bind, CallReturnCorrect.env] at member
  · intro serial equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

instance (op : LocalLowering.Op) (env : Environment) :
    Decidable (LocalLowering.LocalConditions cfg env CallReturnFixture.target.mergedDecls op) := by
  cases op <;> dsimp [LocalLowering.LocalConditions]
  all_goals infer_instance

theorem conditions (i : Nat) : result.summary.Conditions cfg (environment i)
    CallReturnFixture.target.mergedDecls := by
  have checked : result.output.items.all (fun item ↦ decide
      (LocalLowering.LocalConditions cfg (environment i)
        CallReturnFixture.target.mergedDecls item.op)) = true := by
    change result.output.items.all (fun item ↦ decide
      (LocalLowering.LocalConditions cfg (environment 0)
        CallReturnFixture.target.mergedDecls item.op)) = true
    decide +kernel
  exact fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked item member)

noncomputable def constructed (i fuel : Nat) :
    HistoryReceipt cfg (environment i) (context i) CallReturnFixture.target.mergedDecls
      CallReturnFixture.source.gadgets fuel {} body [({} : Cursor)] result :=
  lower_history cfg (environment i) (context i) CallReturnFixture.target.mergedDecls
    CallReturnFixture.source.gadgets fuel {} body [{}] result (by decide +kernel)
    (by decide +kernel) lowered (conditions i)
    (by intro cursor member; rcases List.mem_singleton.mp member with rfl; exact entry i)

/-- Caller state, logical allocation and record base are arbitrary; histories are generated. -/
theorem returned (i fuel : Nat) (caller : Cursor) (callerState : CompilerContext.State)
    (callerCtx : Instrument.Context) (callerBase recordBase : IdxExpr)
    (family : caller.family = "LogicalAncilla")
    (valid : CompilerContext.Invariant (CallReturnCorrect.env i) callerCtx callerBase
      callerState caller) (output : Cursor) (member : output ∈ (constructed i fuel).after) :
    ∃ history, ContextHistory.Relates (environment i) {} result.after {} output history ∧
      CompilerContext.Invariant (CallReturnCorrect.env i) callerCtx callerBase
        (returnState callerState CallReturnCorrect.args recordBase result)
        (returnCursor caller (CallReturnCorrect.env i) CallReturnCorrect.args recordBase
          result history) := by
  obtain ⟨input, inputMember, history, related, preserved⟩ :=
    (constructed i fuel).returned rfl (by
      intro input inputMember
      rcases List.mem_singleton.mp inputMember with rfl
      exact family.symm) valid output member recordBase
  rcases List.mem_singleton.mp inputMember with rfl
  exact ⟨history, related, preserved⟩

noncomputable def guarded (e fuel : Nat) :
    HistoryReceipt RotationContext.cfg (RotationContext.environment e)
      (CheckedExecution.sourceContext (RotationContext.environment e))
      (RotationContext.result.summary.declarations RotationContext.cfg) [] fuel {}
      RotationContext.body [DynamicFileStructure.initialCursor (RotationContext.environment e)]
      RotationContext.result :=
  lower_history RotationContext.cfg (RotationContext.environment e)
    (CheckedExecution.sourceContext (RotationContext.environment e))
    (RotationContext.result.summary.declarations RotationContext.cfg) [] fuel {}
    RotationContext.body _ RotationContext.result (by decide +kernel) (by decide +kernel)
    RotationContext.lowered (LocalLowering.generated_conditions _ _ _ (RotationContext.operands e))
    (by intro cursor member; rcases List.mem_singleton.mp member with rfl
        exact RotationContext.entry e)

theorem guarded_histories (e fuel : Nat) : ContextHistory.Branches (RotationContext.environment e)
    {} RotationContext.result.after
    [DynamicFileStructure.initialCursor (RotationContext.environment e)] (guarded e fuel).after :=
  (guarded e fuel).histories

theorem guarded_ports (e fuel : Nat) :
    (guarded e fuel).after.map (fun cursor ↦ cursor.addressing.ancilla 1) =
      [some ("LogicalAncilla", 1, 0), none] := by rfl

theorem guarded_reservations (e fuel : Nat) :
    (guarded e fuel).after.map (fun cursor ↦ cursor.reserved) = [2, 2] := by rfl

theorem sparse_histories (e gap fuel : Nat) : ∃ after,
    SparseReplay.Derivation RotationContext.cfg.code
      (SparseHierarchy.result.summary.declarations RotationContext.cfg)
      [DynamicFileStructure.initialCursor (SparseHierarchy.environment e gap)]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (SparseHierarchy.environment e gap)) RotationContext.body)
      (DynamicPreparationMatch.spine
        (SparseHierarchy.result.output.tree RotationContext.cfg
          (SparseHierarchy.environment e gap)))
      after ∧
      (∀ c ∈ after, SparseInvariant RotationContext.cfg (SparseHierarchy.environment e gap)
        (CheckedExecution.sourceContext (SparseHierarchy.environment e gap))
        SparseHierarchy.result.after c) ∧
      ContextHistory.Branches (SparseHierarchy.environment e gap) SparseHierarchy.state
        SparseHierarchy.result.after
        [DynamicFileStructure.initialCursor (SparseHierarchy.environment e gap)] after := by
  apply sparse_history RotationContext.cfg (SparseHierarchy.environment e gap)
    (CheckedExecution.sourceContext (SparseHierarchy.environment e gap))
    (SparseHierarchy.result.summary.declarations RotationContext.cfg) [] fuel
    SparseHierarchy.state RotationContext.body _ SparseHierarchy.result
    (by decide +kernel) (by decide +kernel) SparseHierarchy.lowered
    (LocalLowering.generated_conditions _ _ _ (SparseHierarchy.operands e gap)) (by simp)
  intro cursor member
  rcases List.mem_singleton.mp member with rfl
  exact SparseHierarchy.entry e gap

#verify_clean lowered
#verify_clean emitted_surface
#verify_clean entry
#verify_clean conditions
#verify_clean constructed
#verify_clean returned
#verify_clean guarded
#verify_clean guarded_histories
#verify_clean guarded_ports
#verify_clean guarded_reservations
#verify_clean sparse_histories

end FormalRV.CompilerExportTests.ConstructedHistory
