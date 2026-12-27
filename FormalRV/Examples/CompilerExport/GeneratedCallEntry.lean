import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyPorts
import FormalRV.Examples.CompilerExport.CallReturnCorrect
import FormalRV.Examples.CompilerExport.LookupRecursionFixture

/-! Actual parsed gadget bodies and caller prefix. Entry and complete refresh-body replay
are constructed, including a Y preparation that overwrites only the middle port of the caller's
CCZ preparation. No callee replay, active-port history or record-return witness is an input. -/
namespace FormalRV.CompilerExportTests.GeneratedCallEntry

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallReturnFixture (source target)
open CallReturnCorrect (env context before after)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def cfg : LocalLowering.Config := { code := CallReturnCorrect.code }
def offset : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
def empty := CallEntryState.empty

def prefixSource : QParamPPMAST := match source.progBody with
  | some (.app first (.app second _)) => .app first second
  | _ => .nop

def prefixCandidate := ScopedSequenceRecords.lower cfg 1 empty prefixSource

theorem prefix_accepted : prefixCandidate.toOption.isSome = true := by decide +kernel

#verify_clean prefix_accepted

def compiledPrefix := prefixCandidate.toOption.get prefix_accepted

theorem prefix_cursor (n : Nat) : compiledPrefix.2.execute offset 0 (env n) {} = before n := rfl

#verify_clean prefix_cursor

theorem initial (n : Nat) : ScopedCursorContext.Invariant cfg offset 0 (env n) (context n)
    empty ({} : Cursor) := by
  refine ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    change some i = some (0 + i)
    simp

#verify_clean initial

theorem initial_floors (n : Nat) :
    ScopedResourceContext.Invariant cfg (env n) offset empty ({} : Cursor) := by
  refine ⟨by simp, by simp [env], by simp [env], by simp [env], ?_⟩
  intro serial equal
  have size := congrArg String.length equal
  simp only [String.length_append] at size
  change 15 + serial.repr.length = 14 at size
  omega

#verify_clean initial_floors

theorem prefix_valid (n : Nat) : ScopedSparseReplay.Invariant cfg offset 0 (env n)
    (context n) compiledPrefix.1.after (before n) := by
  have dense := compiledPrefix.2.context (initial n) (by decide) (by decide)
  rw [prefix_cursor] at dense
  exact ScopedSparseReplay.of_dense dense ⟨Nat.le_refl _, rfl⟩

#verify_clean prefix_valid

theorem prefix_floors (n : Nat) : ScopedResourceContext.Invariant cfg (env n) offset
    compiledPrefix.1.after (before n) := by
  simpa only [prefix_cursor] using!
    ScopedResourceContext.sequence compiledPrefix.2 (initial_floors n) 0

#verify_clean prefix_floors

def args : List GExpr := [.add (.var "i") (.lit 1), .lit 1]

def candidate (n : Nat) := CallBodyConstruction.generate cfg offset 0 2 0 (env n)
  compiledPrefix.1.after source.gadgets target.mergedDecls "refresh" args

theorem accepted (n : Nat) : (candidate n).isSome = true := rfl

#verify_clean accepted

def compiled (n : Nat) := (candidate n).get (accepted n)

theorem caller_names (n : Nat) : ChoiceSpine.Fresh (env n) :=
  ScopedLoopEnvironment.names {} "i" n rfl (fun _ ↦ ⟨rfl, rfl⟩)

#verify_clean caller_names

theorem generated_history (n fuel : Nat) :
    ∃ certificate, SparseReplay.certifyAll cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets (fuel + 1) (context n)
        (.call "refresh" args (.gen (.var idxVar))))
      ((compiled n).body.tree (compiled n).environment) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (compiled n).environment
        (compiled n).output.after.records c.records) ∧
      ∀ gs targetFuel, GuardedTargetExecution.expand gs (compiled n).body.budget targetFuel
        (CheckedExecution.targetContext (compiled n).environment)
        (compiled n).output.instructions = .ok ((compiled n).body.tree (compiled n).environment) :=
  (compiled n).certifies (context n) [before n] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_valid n)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_floors n)
    (by decide) (by decide) (by decide) (by decide) (caller_names n) fuel

#verify_clean generated_history

theorem exact_after_zero :
    (SparseReplay.certifyAll cfg.code target.mergedDecls [before 0]
      (SourceExecution.expand source.gadgets (1) (context 0)
        (.call "refresh" args (.gen (.var idxVar))))
      ((compiled 0).body.tree (compiled 0).environment)).map SparseReplay.Certificate.after =
        some [after 0] := by
  rfl

#verify_clean exact_after_zero

theorem hidden_formal_refused :
    (CallEntryAdmission.admit [{ name := "bad", params := ["rv_database"], body := .nop }]
      "bad" [.lit 0]).isSome = false := rfl

#verify_clean hidden_formal_refused

theorem nested_hidden_read_refused :
    (CallEntryAdmission.admit
      [{ name := "outer", params := [], body := .call "inner" [] (.gen (.var idxVar)) },
       { name := "inner", params := [], body := .prepMagic .yState (.var "rv_recbase") }]
      "outer" []).isSome = false := rfl

#verify_clean nested_hidden_read_refused

theorem guard_name_capture_refused :
    (CallEntryAdmission.admit [{ name := "bad", params := ["rv_g0"], body := .nop }]
      "bad" [.lit 0]).isSome = false := rfl

#verify_clean guard_name_capture_refused

theorem wrong_arity_refused :
    (CallEntryAdmission.admit source.gadgets "refresh" [.lit 0]).isSome = false := rfl

#verify_clean wrong_arity_refused

def returnCandidate (n : Nat) := CallBodyReturn.generate cfg offset 0 2 0 (env n)
  compiledPrefix.1.after source.gadgets target.mergedDecls "refresh" args

theorem return_accepted (n : Nat) : (returnCandidate n).isSome = true := rfl

#verify_clean return_accepted

def returning (n : Nat) := (returnCandidate n).get (return_accepted n)

def callerRecords :=
  (RecordContextLowering.initial offset 0 compiledPrefix.1.after).records

theorem returned_records (n fuel : Nat) :
    ∃ certificate, SparseReplay.certifyAll cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets (fuel + 1) (context n)
        (.call "refresh" args (.gen (.var idxVar))))
      ((returning n).compiled.body.tree (returning n).compiled.environment) = some certificate ∧
      ∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (env n)
        (.seq callerRecords (returning n).returned.summary) c.records :=
  (returning n).tracked (context n) [before n] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_valid n)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_floors n)
    (by decide) (by decide) (by decide) (by decide) (caller_names n) fuel callerRecords
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (prefix_valid n))

#verify_clean returned_records

theorem returned_summary (n : Nat) :
    (returning n).returned.summary = (returning 0).returned.summary := rfl

#verify_clean returned_summary

theorem returned_selector (n : Nat) :
    RecursiveRecordSummary.read (env n) .c 1 (returning n).returned.summary =
      .ok (some (2, 4)) := by
  rw [returned_summary]
  rfl

#verify_clean returned_selector

theorem imported_selector (n : Nat) :
    RecursiveRecordSummary.read (env n) .c 0
      (.seq callerRecords (returning n).returned.summary) = .ok (some (0, 2)) := by
  rw [returned_summary]
  rfl

#verify_clean imported_selector

theorem returned_port_scope (n fuel : Nat) :
    ∃ output, SparseReplay.Derivation cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets (fuel + 1) (context n)
        (.call "refresh" args (.gen (.var idxVar))))
      (DynamicPreparationMatch.spine ((compiled n).body.tree (compiled n).environment)) output ∧
      ∀ c ∈ output, FactorCompilation.Scope (env n) (context n) c cfg.base
        (CallBodyPorts.exports (compiled n) ++ ScopedPortRelocation.erase
          (compiledPrefix.1.after.position.bindings.ports.map
            (ScopedPortRelocation.move offset.logical 0))) :=
  CallBodyPorts.scope (compiled n) (context n) [before n] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_valid n)
    (fun c member ↦ List.mem_singleton.mp member ▸ prefix_floors n)
    (by decide) (by decide) (by decide) (by decide) (caller_names n) fuel

#verify_clean returned_port_scope

theorem lookup_entry_admitted : LookupRecursionFixture.source.gadgets.all (fun g ↦
    (CallEntryAdmission.admit LookupRecursionFixture.source.gadgets g.name
      (g.params.map GExpr.var)).isSome) = true := by decide +kernel

#verify_clean lookup_entry_admitted

/-- An explicit remaining M5 gate: entry is accepted, but the common body walk cannot yet
construct the retained nested call. Replace this refusal by a positive theorem when connected. -/
theorem nested_body_pending (n : Nat) :
    (CallBodyConstruction.generate cfg offset 0 2 0 (env n) compiledPrefix.1.after
      source.gadgets target.mergedDecls "wrapper" args).isSome = false := rfl


#verify_clean nested_body_pending

end FormalRV.CompilerExportTests.GeneratedCallEntry
