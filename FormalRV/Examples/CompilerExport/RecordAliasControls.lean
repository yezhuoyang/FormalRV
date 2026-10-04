import FormalRV.Examples.CompilerExport.RecordAliasSnapshot
import FormalRV.Compile.Lowering.Records.RecordComposition
import FormalRV.Compile.FileCertificate.DynamicFileQuantum

/-! A captured actual compiler output from before the latest-writer fix. It is a deliberate
negative artifact: its guard selects the older result whenever the two source indices alias. -/
namespace FormalRV.CompilerExportTests.RecordAliasControls

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open RecordAliasSnapshot (source target)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def environment (i j : Nat) : Environment := { vars := [("i", i), ("j", j)] }
def code := target.codes[0]

def check (i j : Nat) : Bool :=
  match GuardedTargetExecution.expand target.gadgets 128 8
      (CheckedExecution.targetContext (environment i j)) target.body.spine with
  | .error _ => false
  | .ok tree =>
    (DynamicReplayProducer.certifyAll code target.mergedDecls
      [DynamicFileStructure.initialCursor (environment i j)]
      (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment i j))
        (source.progBody.getD .nop)) tree).isSome

theorem aliased_refused : check 0 0 = false := by decide +kernel
theorem separated_accepted : check 0 1 = true := by decide +kernel

theorem older_pair_wrong (index : Nat) :
    RecordLedger.latest .c index [⟨.c, index, (2, 4)⟩, ⟨.c, index, (0, 2)⟩] ≠
      some (0, 2) := by simp [RecordLedger.latest, RecordLedger.sameKey]

theorem no_quantum_receipt (width dataCapacity sourceWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) :
    ¬ Nonempty (DynamicFileQuantum.Certificate source target (environment 0 0) width dataCapacity
      sourceWidth place inventory 128 8 128) := by
  rintro ⟨c⟩
  have declared : target.codes = [code] := rfl
  have same : c.structural.code = code :=
    List.singleton_inj.mp (c.structural.codeDeclared.symm.trans declared)
  have yes := DynamicReplayProducer.certifyAll_complete c.structural.replay.plan (by simp)
  have accepted : check 0 0 = true := by
    unfold check
    rw [c.structural.expanded]
    rw [same] at yes
    rw [c.structural.sourceBody, Option.getD_some]
    exact yes
  rw [aliased_refused] at accepted
  cases accepted

def old : SymbolicRecordLookup.Entry := ⟨.c, .var "i", ⟨.lit 0, .lit 2⟩, true⟩
def newer (index : FormalRV.QEC.Parametric.IdxExpr) (certain : Bool := true) :
    SymbolicRecordLookup.Entry := ⟨.c, index, ⟨.lit 2, .lit 4⟩, certain⟩

theorem symbolic_alias_refused :
    SymbolicRecordLookup.resolve .c (.var "i") [newer (.var "j"), old] = .error () := by
  decide +kernel

theorem symbolic_latest :
    SymbolicRecordLookup.resolve .c (.var "i") [newer (.var "i"), old] =
      .ok (some (newer (.var "i")).band) := by decide +kernel

theorem uncertain_alias_refused :
    SymbolicRecordLookup.resolve .c (.var "i") [newer (.var "i") false, old] = .error () := by
  decide +kernel

/-- Natural subtraction saturates at zero: i-1 and i are not uniformly separated. -/
theorem saturated_subtraction_refused :
    SymbolicRecordLookup.resolve .c (.var "i")
      [newer (.sub (.var "i") (.lit 1)), old] = .error () := by decide +kernel

/-- The optional newer writer is disjoint for every scalar/table valuation and guard outcome. -/
theorem guarded_separation (env : Environment) (taken : Bool)
    (initial : ExecutionSimulation.Records) :
    (RecordLedger.apply (SymbolicRecordLookup.history env
      [(newer (.add (.var "i") (.lit 1)) false, taken), (old, true)]) initial).lookup
      .c (env.eval (.var "i")) = some (old.band.at env) := by
  apply SymbolicRecordLookup.selector
  · intro item hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [newer, old]
  · change SymbolicRecordLookup.resolve .c (.var "i")
      [newer (.add (.var "i") (.lit 1)) false, old] = .ok (some old.band)
    decide +kernel

#verify_clean aliased_refused
#verify_clean separated_accepted
#verify_clean older_pair_wrong
#verify_clean no_quantum_receipt
#verify_clean symbolic_alias_refused
#verify_clean symbolic_latest
#verify_clean uncertain_alias_refused
#verify_clean saturated_subtraction_refused
#verify_clean guarded_separation

end FormalRV.CompilerExportTests.RecordAliasControls
