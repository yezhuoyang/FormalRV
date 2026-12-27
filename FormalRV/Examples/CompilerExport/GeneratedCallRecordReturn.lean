import FormalRV.Compile.Lowering.RecordCompiler.LinkedCallRecordReturn
import FormalRV.Compile.Lowering.RecordCompiler.RecursiveRecordCompiler
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.DescendingNestedFixture

/-! Return the actual inner body of the nested descending example through simultaneous
argument substitution. Its retained ascending loop writes a recursive record summary.
Body histories come from the common compiler; this tests the record-return component,
not a retained-call node or framed QEC decoding. -/
namespace FormalRV.CompilerExportTests.GeneratedCallRecordReturn

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingNestedFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

def source := match DescendingNestedFixture.source.progBody with
  | some (.app (.forRangeDown _ _ body) _) => body
  | _ => .nop

theorem actual_loop : ∃ lo hi body, source = .forRange "j" lo hi body := by
  exact ⟨_, _, _, rfl⟩

def start := RecordContextLowering.initial offset 0 empty

def bodyCandidate := RecursiveRecordCompiler.lower cfg [] offset 0 1 0 start []
  target.mergedDecls source

theorem body_accepted : bodyCandidate.isSome = true := by decide +kernel

def compiled := bodyCandidate.get body_accepted

def linked := LinkedRecordCompilerCertificate.ofReceipt compiled.2 target.gadgets

def args : List (String × IdxExpr) := [("i", .var "n")]

def candidate := RecursiveCallReturn.generate args start.records
  compiled.1.after.records

theorem accepted : candidate.isSome = true := by decide +kernel

def returned := candidate.get accepted

theorem captured_actual_refused :
    (RecursiveCallReturn.generate [("i", .var "j")] start.records
      compiled.1.after.records).isSome = false := by
  decide +kernel

def callee (n : Nat) := CallSubstitution.bind (ScopedLoopExit.environment n) args

theorem initial (n : Nat) : ScopedSparseReplay.Invariant cfg offset 0 (callee n)
    (CheckedExecution.sourceContext (callee n)) empty ({} : Cursor) := by
  refine ⟨Nat.zero_le _, ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    rfl

theorem initial_floors (n : Nat) :
    ScopedResourceContext.Invariant cfg (callee n) offset empty ({} : Cursor) := by
  refine ⟨by simp, by simp [callee, CallSubstitution.bind, ScopedLoopExit.environment],
    by simp [callee, CallSubstitution.bind, ScopedLoopExit.environment],
    by simp [callee, CallSubstitution.bind, ScopedLoopExit.environment], ?_⟩
  intro serial equal
  have size := congrArg String.length equal
  simp only [String.length_append] at size
  change 15 + serial.repr.length = 14 at size
  omega

theorem names (n : Nat) : ChoiceSpine.Fresh (callee n) := by
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ "i" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.yesName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no : ChoiceSpine.noName serial ≠ "i" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.noName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simpa [callee, CallSubstitution.bind, args, List.lookup,
    beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no] using!
      ScopedLoopExit.initial_names n serial

theorem root
    (d : LinkedRecordCompilerCertificate.Receipt cfg [] offset 0 1 [] decls 0 start program
      output gadgets)
    (recordReturn : RecursiveCallReturn.Certificate args start.records output.after.records)
    (n fuel : Nat) (caller : RecursiveRecordSummary.Summary)
    (enough : d.sourceFuel (callee n) ≤ fuel) :
    ∃ after, SparseReplay.Derivation cfg.code decls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (callee n)) program)
      (DynamicPreparationMatch.spine (d.tree (callee n))) after ∧
      ∀ final ∈ after, RecursiveRecordExtension.Extension (ScopedLoopExit.environment n) caller
        (.seq caller recordReturn.summary) ({} : Cursor).records final.records := by
  have ready : PlacedAllocation.Ready (callee n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨after, replay, extensions⟩ := LinkedCallRecordReturn.histories d recordReturn caller
    (ScopedLoopExit.environment n) (CheckedExecution.sourceContext (callee n)) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial _)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial_floors _)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (initial _))
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (names n) fuel enough
  refine ⟨after, replay, ?_⟩
  intro final member
  obtain ⟨input, present, extension⟩ := extensions final member
  exact List.mem_singleton.mp present ▸ extension

theorem histories (n fuel : Nat) (caller : RecursiveRecordSummary.Summary) :
    ∃ after, SparseReplay.Derivation cfg.code target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (callee n)) source)
      (DynamicPreparationMatch.spine (linked.tree (callee n))) after ∧
      ∀ final ∈ after, RecursiveRecordExtension.Extension (ScopedLoopExit.environment n) caller
        (.seq caller returned.summary) ({} : Cursor).records final.records :=
  root linked returned n fuel caller (Nat.zero_le _)

#verify_clean actual_loop
#verify_clean body_accepted
#verify_clean accepted
#verify_clean captured_actual_refused
#verify_clean initial
#verify_clean initial_floors
#verify_clean names
#verify_clean root
#verify_clean histories

end FormalRV.CompilerExportTests.GeneratedCallRecordReturn
