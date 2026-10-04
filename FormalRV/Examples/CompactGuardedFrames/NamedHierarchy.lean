import FormalRV.Examples.CompactGuardedFrames.NamedCell
import FormalRV.QParamSpecSys.Guarded.GuardedPrimitiveReceipt
import FormalRV.QParamSpecSys.Guarded.GuardedExactRebinding

/-! Recursive named-source evidence for every local guarded path. The callee body is linked
structurally to its actual six source instructions. Its immediate-child receipt reuses the
saved physical and service proofs, and arbitrary lexical callers reuse that same evidence.
-/
namespace FormalRV.Examples.CompactGuardedFrames.NamedHierarchy
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open Materialize SystemInstrumentTrace SystemInstrumentPaths
open GuardedBoundaryAssembly GuardedBoundaryHierarchy
open SourceSSA (Variant)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def locals (q slot : Nat) : Bindings := [("q", q), ("slot", slot)]

theorem primitive_source (variant : Variant) (n q slot time : Nat) (chosen : Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 0 (locals q slot) time
      SourceSSA.cell.body (CellResources.events n q slot time chosen)
      ((CellResources.raw chosen).map (fun op ↦
        Entry.primitive (instantiateOp (SourceSSA.localBindings n q slot) time op))) := by
  cases chosen
  · exact .sequence (.primitive rfl) (.sequence (.primitive rfl)
      (.sequence (.primitive rfl) (.skipped rfl)))
  · exact .sequence (.primitive rfl) (.sequence (.primitive rfl)
      (.sequence (.primitive rfl) (.taken rfl (.sequence (.primitive rfl)
        (.sequence (.primitive rfl) (.primitive rfl))))))

theorem children_source (variant : Variant) (n q slot time : Nat) (chosen : Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 0 (locals q slot) time
      SourceSSA.cell.body (CellResources.events n q slot time chosen)
      (GuardedPrimitiveReceipt.children
        (NamedCell.implementation n q slot time chosen)).entries := by
  have exact := reifies_map (SourceSSA.localBindings n q slot) time (CellResources.raw chosen)
    (by cases chosen <;> rfl)
  have same := SystemPathReification.unique exact (CellResources.reifies n q slot time chosen)
  change Layout _ _ _ _ _ _ _ _ _ _ ((CellResources.ops q slot time chosen).map Entry.primitive)
  rw [← same, List.map_map]
  exact primitive_source variant n q slot time chosen

theorem family (variant : Variant) (n q slot time : Nat) :
    GuardedNamedTransport.Family (timing := CellResources.timing)
      (extra := VerifiedResources.factoryDemand [])
      (NamedCell.certificate variant n q slot time) := by
  intro trace allowed
  change CellResources.language n q slot (0 + time) trace at allowed
  rw [Nat.zero_add] at allowed
  obtain ⟨chosen, rfl⟩ := CellResources.paths_exact n q slot time trace allowed
  refine ⟨Protocol.initial [], NamedCell.implementation n q slot time chosen, ?_,
    GuardedPrimitiveReceipt.children (NamedCell.implementation n q slot time chosen), ?_,
    ⟨GuardedPrimitiveReceipt.receipt (NamedCell.implementation n q slot time chosen)⟩⟩
  · change (NamedCell.implementation n q slot time chosen).summary.outputs.length = 0
    rw [NamedCell.returned n q slot time chosen]
    rfl
  · change Layout _ _ _ _ _ 0 (locals q slot) (0 + time) _ _ _
    rw [Nat.zero_add]
    exact children_source variant n q slot time chosen

theorem literal_call (variant : Variant) (n q slot time : Nat) (chosen : Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 1 [] 0
      (.call "guardedCell" [.lit q, .lit slot] ⟨.lit time, .ns⟩)
      (CellResources.events n q slot time chosen)
      [.call (NamedCell.implementation n q slot time chosen)] := by
  refine .call (NamedCell.certificate variant n q slot time)
    (NamedCell.implementation n q slot time chosen) ?_
    (GuardedPrimitiveReceipt.children (NamedCell.implementation n q slot time chosen)) ?_
    (GuardedPrimitiveReceipt.receipt (NamedCell.implementation n q slot time chosen))
  · change (NamedCell.implementation n q slot time chosen).summary.outputs.length = 0
    rw [NamedCell.returned n q slot time chosen]
    rfl
  · change Layout _ _ _ _ _ 0 (locals q slot) (0 + time) _ _ _
    rw [Nat.zero_add]
    exact children_source variant n q slot time chosen

theorem caller_scope (variant : Variant) (n q slot start : Nat)
    (target : Bindings) (offset : Nat) (args : List IdxExpr) (time : Time)
    (closed : (time.value :: args).all (exprClosed (target ++ SourceSSA.globals n)) = true)
    (values : GuardedNamedTransport.values (SourceSSA.globals n) target args = [q, slot])
    (epoch : SourceCompletion.start (SourceSSA.globals n) target offset time = start)
    (chosen : Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 1 target offset
      (.call "guardedCell" args time) (CellResources.events n q slot start chosen)
      [.call (NamedCell.implementation n q slot start chosen)] := by
  apply GuardedExactRebinding.layout (literal_call variant n q slot start chosen) closed
  · exact values
  · simpa only [SourceCompletion.start, Time.toNs, nexpr_eval, Nat.zero_add] using epoch

#verify_clean primitive_source
#verify_clean children_source
#verify_clean family
#verify_clean literal_call
#verify_clean caller_scope
end FormalRV.Examples.CompactGuardedFrames.NamedHierarchy
