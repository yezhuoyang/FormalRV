import FormalRV.Examples.CompactGuardedFrames.CellResources
import FormalRV.QParamSpecSys.Instrument.SystemGuardRegistry

/-! The actual gadget's selector is transferred before its whole guarded body. A saved local
guard plan is reused at every argument scope and epoch, then the original symbolic caller loop
uses the canonical named registry. This establishes dependency fences, not QEC predicate equality.
-/
namespace FormalRV.Examples.CompactGuardedFrames.GuardPlans
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open SystemInstrument SystemInstrumentTrace SystemGuardProgram
open SourceSSA (Variant)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def selector := SourceSSA.leaves[2]
def body : SysProg := .seq (.op SourceSSA.leaves[3])
  (.seq (.op SourceSSA.leaves[4]) (.op SourceSSA.leaves[5]))

theorem selector_service (scope : Environment) :
    SystemGuardValidation.serviceCheck scope selector.reads selector = true := by
  simp [SystemGuardValidation.serviceCheck, selector, SourceSSA.leaves,
    SystemGuardRead.operation, Protocol.bandsValid, Protocol.bandKeys, Protocol.recordKeys,
    SourceSSA.selectorBand, RecordBand.lenOf,
    nexpr_eval]

def local_plan (callees : Callees) (scope : Environment) (offset : Nat) :
    Plan CellResources.timing callees scope offset [] SourceSSA.cell.body [] := by
  refine .sequence (.primitive _) (.sequence (.primitive _)
    (.sequence (.primitive _) (.guarded ?_ (.sequence (.primitive _)
      (.sequence (.primitive _) (.primitive _))))))
  change Receipt CellResources.timing scope offset
    (carry scope offset [] selector) [SourceSSA.selectorBand] body
  rw [carry, selector_service]
  refine ⟨0, Nat.zero_lt_succ 0, by decide +kernel, ?_, ?_, ?_⟩
  · simp [SystemGuardAssembly.traffic, Event.reads, selector, SourceSSA.leaves]
  · simpa only [↓reduceIte, List.nil_append, List.drop_zero, List.all_cons, List.all_nil,
      Bool.and_true, selector_service] using (show MachineContract.timed
        CellResources.timing scope selector = true from rfl)
  · change (decide (max (offset + 1000 + 500) 0 ≤ offset + 1500) &&
        (decide (max (offset + 1000 + 500) 0 ≤ offset + 2500) &&
          decide (max (offset + 1000 + 500) 0 ≤ offset + 3500))) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.max_zero]
    omega

theorem registered (variant : Variant) (n q slot start : Nat) :
    SystemGuardRegistry.Admitted CellResources.timing (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 "guardedCell" [q, slot] start := by
  rw [SourceSSA.gadgets_same]
  refine ⟨SourceSSA.cell, rfl, rfl, [], ?_⟩
  exact ⟨local_plan _ _ _⟩

def caller (variant : Variant) (n : Nat) :
    Plan CellResources.timing
      (SystemGuardRegistry.Admitted CellResources.timing (SourceSSA.output variant).gadgets
        (SourceSSA.globals n) 1)
      (SourceSSA.scope n) 0 [] (SourceSSA.output variant).body [] := by
  rw [SourceSSA.source_shape]
  refine .loop (fun _ ↦ []) rfl rfl (fun j member ↦ ?_)
  exact .sequence (.call (registered variant n _ _ _)) (.call (registered variant n _ _ _))

#verify_clean selector_service
#verify_clean local_plan
#verify_clean registered
#verify_clean caller
end FormalRV.Examples.CompactGuardedFrames.GuardPlans
