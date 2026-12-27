import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSelector
import FormalRV.Examples.CompilerExport.GeneratedScopedProgram

/-! Indexed selection from the actual affine producer in AffineLoopRecords.qppm. Its
source loop is parsed by OCaml, lowered by the checked dispatcher, and summarized from
the generated receipt. The selected writer can be any trip, including a non-final one. -/
namespace FormalRV.CompilerExportTests.IndexedRecordSelectors

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open RecursiveRecordSelector (Read resolve)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def source : QParamPPMAST := match AffineLoopRecordsFixture.source.progBody with
  | some (.app first _) => first
  | _ => .nop

def candidate := ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
  AffineLoopRecordsFixture.target.mergedDecls source

theorem compiled : candidate.isSome = true := by decide +kernel

def program := candidate.get compiled

def summary := ScopedProgramRecords.summary program.2

def scope : List SymbolicSelectorRange.Bound := [⟨"j", .lit 1, .add (.var "n") (.lit 1)⟩]

def query : IdxExpr := .add (.mul (.lit 2) (.var "j")) (.lit 1)

def selection := (resolve scope .c query [] summary).toOption

theorem accepted : selection.isSome = true := by decide +kernel

def receipt := selection.get accepted

theorem selected : receipt.1.isSome = true := by decide +kernel

def band := receipt.1.get selected

def selector : Read scope .c query [] summary (some band) := by
  unfold band
  rw [Option.some_get selected]
  exact receipt.2

def environment (n j : Nat) : Environment := { vars := [("n", n), ("j", j)] }

theorem initial (n j : Nat) : ScopedSparseReplay.Invariant cfg offset 0 (environment n j)
    (CheckedExecution.sourceContext (environment n j)) empty ({} : Cursor) := by
  refine ⟨Nat.zero_le _, ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    rfl

theorem floors (n j : Nat) :
    ScopedResourceContext.Invariant cfg (environment n j) offset empty ({} : Cursor) := by
  refine ⟨by simp, by simp [environment], by simp [environment], by simp [environment], ?_⟩
  intro serial equal
  have size := congrArg String.length equal
  simp only [String.length_append] at size
  change 15 + serial.repr.length = 14 at size
  omega

theorem names (n j : Nat) : ChoiceSpine.Fresh (environment n j) := by
  intro serial
  have yes (key : String) (small : key.length = 1) : ChoiceSpine.yesName serial ≠ key := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.yesName, String.length_append, small] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no (key : String) (small : key.length = 1) : ChoiceSpine.noName serial ≠ key := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.noName, String.length_append, small] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simp [environment, List.lookup, beq_eq_false_iff_ne.mpr (yes "n" rfl),
    beq_eq_false_iff_ne.mpr (yes "j" rfl), beq_eq_false_iff_ne.mpr (no "n" rfl),
    beq_eq_false_iff_ne.mpr (no "j" rfl)]

theorem scope_held (lower : 1 ≤ j) (upper : j ≤ n) :
    SymbolicSelectorRange.Holds (environment n j) scope := by
  intro bound member
  obtain rfl := List.mem_singleton.mp member
  simpa [environment, Environment.eval, nexpr_eval] using!
    And.intro lower (Nat.lt_succ_of_le upper)

theorem output_records (n j fuel : Nat) (lower : 1 ≤ j) (upper : j ≤ n) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code AffineLoopRecordsFixture.target.mergedDecls [{}]
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n j)) source)
        (program.2.tree (environment n j)) = some certificate ∧
      ∀ final ∈ certificate.after, final.records.lookup .c (2 * j + 1) =
        some (band.at (environment n j)) := by
  have ready : PlacedAllocation.Ready (environment n j) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, accepted, _, _, _, histories, _⟩ := ScopedProgramRecords.certifies
    program.2 (environment n j) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial n j)
    (fun c member ↦ List.mem_singleton.mp member ▸ floors n j)
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (names n j) fuel
  refine ⟨certificate, accepted, ?_⟩
  intro final member
  obtain ⟨initial, _, executed⟩ := histories final member
  have found := selector.execution (environment n j) (scope_held lower upper) executed
  simpa [query, environment, Environment.eval, nexpr_eval] using! found

theorem first_trip : band.at (environment 3 1) = (0, 2) := by decide +kernel

theorem middle_trip : band.at (environment 3 2) = (2, 4) := by decide +kernel

theorem last_trip : band.at (environment 3 3) = (4, 6) := by decide +kernel

theorem oversized_reader_refused :
    (resolve [⟨"j", .lit 1, .add (.var "n") (.lit 2)⟩] .c query [] summary).toOption.isSome =
      false := by decide +kernel

theorem absent_scope_refused :
    (resolve [] .c query [] summary).toOption.isSome = false := by decide +kernel

def row (key : IdxExpr) (offset : Nat) : RecursiveRecordSummary.Summary :=
  .leaf (.scalar ⟨.c, key,
    ⟨.add (.mul (.var "i") (.lit 4)) (.lit offset),
      .add (.mul (.var "i") (.lit 4)) (.lit (offset + 2))⟩, true⟩)

def overlap : RecursiveRecordSummary.Summary :=
  .range "i" (.lit 0) (.lit 4)
    (.seq (row (.var "i") 0) (row (.add (.var "i") (.lit 1)) 2))

def selectedPair (body : RecursiveRecordSummary.Summary) :=
  ((resolve [] .c (.lit 2) [] body).toOption.bind (fun r ↦ r.1)).map
    (fun band ↦ band.at ({} : Environment))

theorem iteration_before_body : selectedPair overlap = some (8, 10) := by decide +kernel

theorem later_body_write : selectedPair (.range "i" (.lit 0) (.lit 4)
    (.seq (row (.var "i") 0) (row (.var "i") 2))) = some (10, 12) := by decide +kernel

theorem guarded_later_iteration_refused : selectedPair (.range "i" (.lit 0) (.lit 4)
    (.seq (.optional (row (.var "i") 0)) (row (.add (.var "i") (.lit 1)) 2))) = none := by
  decide +kernel

theorem relocated_indexed_band : selectedPair (.shift (.lit 7) overlap) = some (15, 17) := by
  decide +kernel

#verify_clean compiled
#verify_clean accepted
#verify_clean selected
#verify_clean selector
#verify_clean initial
#verify_clean floors
#verify_clean names
#verify_clean scope_held
#verify_clean output_records
#verify_clean first_trip
#verify_clean middle_trip
#verify_clean last_trip
#verify_clean oversized_reader_refused
#verify_clean absent_scope_refused
#verify_clean iteration_before_body
#verify_clean later_body_write
#verify_clean guarded_later_iteration_refused
#verify_clean relocated_indexed_band

end FormalRV.CompilerExportTests.IndexedRecordSelectors
