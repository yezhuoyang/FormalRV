import FormalRV.Examples.GuardedNamedPorts.HierarchyChildren
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy

/-! Retain both optional-call receipts inside the batch proof on both authored machines.
The source-linked hierarchy supplements the existing root caller and physical resource proofs.
No internal call may be replaced with its flat physical operations in the hierarchy relation.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Hierarchy
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open GuardedBoundaryAssembly Opaque
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

theorem child_traces (slow a b : Bool) : localEvents slow a b =
    childEvents slow false a ++ childEvents slow true b := by
  simp only [childEvents, childInventory, resolved_child, childLocals, parentLocals,
    Assembly.resolved_parent, childStart, SourceCompletion.arguments, SourceCompletion.start]
  cases slow <;> cases a <;> cases b <;> rfl

def parentChildren (slow a b : Bool) : Block (timing slow) (env slow)
    (VerifiedResources.factoryDemand []) (localEvents slow a b) where
  entries := [.call (childImplementation slow false a), .call (childImplementation slow true b)]
  reifies := by
    rw [child_traces]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Entry.group,
      Implementation.group, childImplementation] using
      reifies_append (child_reified slow false a) (child_reified slow true b)

def parentReceipt (slow a b : Bool) := (GuardedBoundaryParents.check
  (parentChildren slow a b) (implementation slow a b)).get (by
    cases slow <;> cases a <;> cases b <;> decide +kernel)

theorem parent_locals (slow : Bool) : parentLocals slow = [("q", 1), ("base", 0), ("n", 2)] := by
  cases slow <;> decide +kernel

theorem parent_source (slow a b : Bool) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 1 (parentLocals slow)
      (startNs slow) (parent slow).gadget.body (localEvents slow a b)
      (parentChildren slow a b).entries := by
  have first := GuardedBoundaryHierarchy.Layout.call (namedChild slow false)
    (childImplementation slow false a) (by cases slow <;> cases a <;> decide +kernel)
    (childBlock slow false a) (child_source slow false a) (childReceipt slow false a)
  have second := GuardedBoundaryHierarchy.Layout.call (namedChild slow true)
    (childImplementation slow true b) (by cases slow <;> cases b <;> decide +kernel)
    (childBlock slow true b) (child_source slow true b) (childReceipt slow true b)
  have trips : GuardedBoundaryHierarchy.Trips (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 1 (parentLocals slow) (startNs slow)
      "j" 0 (period slow) (.call "optional" childArgs ⟨.lit 0, .ns⟩) [0, 1]
      (childEvents slow false a ++ (childEvents slow true b ++ []))
      ([Entry.call (childImplementation slow false a)] ++
        ([Entry.call (childImplementation slow true b)] ++ [])) :=
    .cons first (.cons second .nil)
  change GuardedBoundaryHierarchy.Layout _ _ _ _ _ _ _ _ _ _
    [Entry.call (childImplementation slow false a), Entry.call (childImplementation slow true b)]
  rw [Assembly.resolved_parent, child_traces]
  cases slow <;> cases a <;> cases b
  all_goals
    apply GuardedBoundaryHierarchy.Layout.loop (by decide +kernel)
    simpa [parent_locals, period, childArgs, Time.toNs, envOf,
      nexpr_eval] using trips

def rootMeasure : SysOp where
  kind := .measure 1
  qubits := [Site.dataAt (.lit 0)]
  startAt := ⟨.lit 0, .ns⟩
  writes := [⟨.lit 0, .lit 0, .c⟩]

def rootDecode (slow : Bool) : SysOp where
  kind := .decodeSyndrome (.lit 1)
  qubits := []
  startAt := ⟨.lit (if slow then 1100 else 300), .ns⟩
  reads := [⟨.lit 0, .lit 0, .c⟩]

def rootPulse (slow : Bool) : SysOp where
  kind := .gate1q 0
  qubits := [Site.dataAt (.lit 3)]
  startAt := ⟨.lit (startNs slow), .ns⟩

theorem root_shape (slow : Bool) : (file slow).body =
    .seq (.op rootMeasure) (.seq (.op (rootDecode slow)) (.seq (.op (rootPulse slow))
      (.call "batch" [.lit 1, .lit 0, .lit 2] ⟨.lit (startNs slow), .ns⟩))) := by
  cases slow <;> decide +kernel

theorem root_events_shape (slow a b : Bool) : events slow a b =
    [⟨env slow, 0, rootMeasure⟩] ++ ([⟨env slow, 0, rootDecode slow⟩] ++
      ([⟨env slow, 0, rootPulse slow⟩] ++ localEvents slow a b)) := by
  cases slow <;> cases a <;> cases b <;> rfl

theorem root_entries_shape (slow a b : Bool) : (block slow a b).entries =
    [Entry.primitive (instantiateOp (file slow).witness 0 rootMeasure)] ++
      ([Entry.primitive (instantiateOp (file slow).witness 0 (rootDecode slow))] ++
        ([Entry.primitive (instantiateOp (file slow).witness 0 (rootPulse slow))] ++
          [Entry.call (implementation slow a b)])) := by
  have first : (ops slow a b).take 3 =
      [instantiateOp (file slow).witness 0 rootMeasure,
        instantiateOp (file slow).witness 0 (rootDecode slow),
        instantiateOp (file slow).witness 0 (rootPulse slow)] := by
    cases slow <;> cases a <;> cases b <;> decide +kernel
  change ((ops slow a b).take 3).map Entry.primitive ++ _ = _
  rw [first]
  rfl

theorem source_hierarchy (slow a b : Bool) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (file slow).body
      (events slow a b) (block slow a b).entries := by
  have parentCall := GuardedBoundaryHierarchy.Layout.call (parent slow)
    (implementation slow a b) (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (parentChildren slow a b) (by
      simpa only [SourceCompletion.start, Time.toNs, nexpr_eval, Nat.zero_add]
        using parent_source slow a b) (parentReceipt slow a b)
  rw [root_entries_shape, root_shape, root_events_shape]
  refine .sequence (.primitive ?_) (.sequence (.primitive ?_)
    (.sequence (.primitive ?_) parentCall)) <;> cases slow <;> decide +kernel

theorem every_source_path (slow : Bool) :
    GuardedBoundaryHierarchy.Contract (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (file slow).body := by
  intro trace allowed
  obtain ⟨a, b, rfl⟩ := source_choices slow trace allowed
  exact ⟨_, source_hierarchy slow a b⟩

#verify_clean parentReceipt
#verify_clean parent_source
#verify_clean source_hierarchy
#verify_clean every_source_path
end FormalRV.Examples.GuardedNamedPorts.Hierarchy

