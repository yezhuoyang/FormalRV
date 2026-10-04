import FormalRV.Compile.Lowering.Records.LoopRecordSummary
import FormalRV.Compile.Lowering.Records.AffineLoopSummary
import FormalRV.Compile.Lowering.Records.AffineLoopLookup
import FormalRV.Compile.Lowering.Records.AffineLoopReturn
import FormalRV.Compile.FileCertificate.ConstructedTraversal
import FormalRV.Examples.CompilerExport.LoopRecordOrderSnapshot
import FormalRV.Examples.CompilerExport.LoopRecordOrderFixture

/-! The frozen pre-fix artifact selected a first-iteration record after a second-iteration
overwrite. It must remain rejected. The repaired compiler preserves same-trip overwrites. -/
namespace FormalRV.CompilerExportTests.LoopRecordOrder

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (File Prog)
open RecordLedger LoopRecordSummary
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def crossed (i site : Nat) : List Write :=
  [⟨.c, i + site, (i * 4 + site * 2, i * 4 + site * 2 + 2)⟩]

theorem execution_latest : latest .c 1 (executed [1, 0] [1, 0] crossed) = some (4, 6) := by
  decide +kernel

theorem grouped_latest : latest .c 1 (grouped [1, 0] [1, 0] crossed) = some (2, 4) := by
  decide +kernel

theorem order_matters :
    latest .c 1 (executed [1, 0] [1, 0] crossed) ≠
      latest .c 1 (grouped [1, 0] [1, 0] crossed) := by
  rw [execution_latest, grouped_latest]
  decide

theorem separation_fails : ¬ SeparatedRows [1, 0] [1, 0] crossed := by
  intro h
  have collision := h 1 (by simp) 0 (by simp) (by decide)
    0 (by simp) 1 (by simp) ⟨.c, 1, 4, 6⟩ (by simp [crossed])
    ⟨.c, 1, 2, 4⟩ (by simp [crossed])
  exact collision ⟨rfl, rfl⟩

theorem old_output_rejected :
    (ConstructedTraversal.certify LoopRecordOrderSnapshot.source LoopRecordOrderSnapshot.target
      {} 8 128).isSome = false := by decide +kernel

/-- The offending selector is the only edit; its corrected band is accepted against the
original source, rather than changing the source to match the incorrect old target. -/
def corrected : File :=
  { LoopRecordOrderSnapshot.target with body :=
    (LoopRecordOrderSnapshot.target.body.spine.modify 1 (fun _ ↦
      .stmt (.condFrame [.bits .cRec ⟨.lit 4, .lit 6⟩ 0]
        [⟨"LogicData", .lit 0, .lit 0, .x, 0⟩]))).foldr .seq .skip }

theorem corrected_output_accepted :
    (ConstructedTraversal.certify LoopRecordOrderSnapshot.source corrected {} 8 128).isSome =
      true := by decide +kernel

theorem actual_same_trip_accepted :
    (ConstructedTraversal.certify LoopRecordOrderFixture.source LoopRecordOrderFixture.target
      {} 8 128).isSome = true := by decide +kernel

def sameTrip (i site : Nat) : List Write :=
  [⟨.c, i, (i * 4 + site * 2, i * 4 + site * 2 + 2)⟩]

/-- Arbitrarily many iterations may contain several writes to the same trip's source slot.
Site grouping preserves every latest-record lookup, including reads of earlier caller records. -/
theorem same_trip_summary (count : Nat) (initial : ExecutionSimulation.Records)
    (reg : CReg) (index : Nat) :
    (RecordLedger.apply (executed (List.range count).reverse [1, 0] sameTrip) initial).lookup
        reg index =
      (RecordLedger.apply (grouped (List.range count).reverse [1, 0] sameTrip) initial).lookup
        reg index := by
  apply LoopRecordSummary.lookup
  apply affine_same _ _ _ 0 1 (by decide)
  intro i hi s hs w hw
  have same := List.mem_singleton.mp hw
  subst w
  simp

theorem crossed_summary_refused :
    AffineLoopSummary.check 2 [1, 0] (fun site ↦ ⟨.c, site, 1⟩) = false := by decide +kernel

theorem same_trip_summary_checked (count : Nat) :
    AffineLoopSummary.check count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) = true := by
  simp [AffineLoopSummary.check, AffineLoopSummary.Compatible]

theorem disjoint_summary_checked :
    AffineLoopSummary.check 2 [1, 0] (fun site ↦ ⟨.c, site * 4, 1⟩) = true := by
  decide +kernel

theorem guarded_summary_lookup (count : Nat) (taken : Nat → Nat → Bool)
    (pairs : Nat → Nat → TargetExecution.Pair) (initial : ExecutionSimulation.Records)
    (reg : CReg) (index : Nat) :
    (RecordLedger.apply (executed (List.range count).reverse [1, 0]
      (AffineLoopSummary.cell (fun _ ↦ ⟨.c, 0, 1⟩) pairs taken)) initial).lookup reg index =
    (RecordLedger.apply (grouped (List.range count).reverse [1, 0]
      (AffineLoopSummary.cell (fun _ ↦ ⟨.c, 0, 1⟩) pairs taken)) initial).lookup reg index :=
  AffineLoopSummary.lookup count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) pairs taken
    (same_trip_summary_checked count) initial reg index

def pairs (i site : Nat) : TargetExecution.Pair := (i * 4 + site * 2, i * 4 + site * 2 + 2)

theorem selector_computed (count chosen : Nat) (inside : chosen < count) :
    AffineLoopLookup.resolve count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) (fun _ ↦ true)
      pairs .c chosen = .ok (some (chosen * 4 + 2, chosen * 4 + 4)) := by
  simp [AffineLoopLookup.resolve, same_trip_summary_checked, AffineLoopLookup.readSites,
    AffineLoopLookup.readEntry, AffineLoopSummary.Entry.index, pairs, inside, Nat.add_assoc,
    Except.bind, Bind.bind]

theorem selector_latest (count chosen : Nat) (inside : chosen < count) :
    latest .c chosen (executed (List.range count).reverse [1, 0]
      (AffineLoopSummary.cell (fun _ ↦ ⟨.c, 0, 1⟩) pairs (fun _ _ ↦ true))) =
      some (chosen * 4 + 2, chosen * 4 + 4) :=
  AffineLoopLookup.resolve_sound count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) (fun _ ↦ true)
    pairs (fun _ _ ↦ true) (by intros; rfl) .c chosen _ (selector_computed count chosen inside)

theorem guarded_hit_refused :
    AffineLoopLookup.resolve 2 [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) (fun _ ↦ false)
      pairs .c 1 = .error () := by decide +kernel

theorem crossed_hit_refused :
    AffineLoopLookup.resolve 2 [1, 0] (fun site ↦ ⟨.c, site, 1⟩) (fun _ ↦ true)
      pairs .c 1 = .error () := by decide +kernel

theorem caller_selector_latest (count chosen base : Nat) (inside : chosen < count)
    (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((executed (List.range count).reverse [1, 0]
      (AffineLoopSummary.cell (fun _ ↦ ⟨.c, 0, 1⟩) pairs (fun _ _ ↦ true))).map
        (RecordLedger.shifted base)) caller).lookup .c chosen =
      some (base + (chosen * 4 + 2), base + (chosen * 4 + 4)) :=
  AffineLoopReturn.lookup count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩) (fun _ ↦ true)
    pairs (fun _ _ ↦ true) (by intros; rfl) .c chosen _ (selector_computed count chosen inside)
    base caller

theorem untouched_register (count base index : Nat) (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((executed (List.range count).reverse [1, 0]
      (AffineLoopSummary.cell (fun _ ↦ ⟨.c, 0, 1⟩) pairs (fun _ _ ↦ true))).map
        (RecordLedger.shifted base)) caller).lookup .m index = caller.lookup .m index := by
  apply AffineLoopReturn.miss_preserves_caller count [1, 0] (fun _ ↦ ⟨.c, 0, 1⟩)
    (fun _ ↦ true) pairs (fun _ _ ↦ true) (by intros; rfl) .m index
  simp [AffineLoopLookup.resolve, same_trip_summary_checked, AffineLoopLookup.readSites,
    AffineLoopLookup.readEntry, Except.bind, Bind.bind]

#verify_clean execution_latest
#verify_clean grouped_latest
#verify_clean order_matters
#verify_clean separation_fails
#verify_clean old_output_rejected
#verify_clean corrected_output_accepted
#verify_clean actual_same_trip_accepted
#verify_clean same_trip_summary
#verify_clean crossed_summary_refused
#verify_clean same_trip_summary_checked
#verify_clean disjoint_summary_checked
#verify_clean guarded_summary_lookup
#verify_clean selector_computed
#verify_clean selector_latest
#verify_clean guarded_hit_refused
#verify_clean crossed_hit_refused
#verify_clean caller_selector_latest
#verify_clean untouched_register

end FormalRV.CompilerExportTests.LoopRecordOrder
