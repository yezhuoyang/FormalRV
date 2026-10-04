import FormalRV.Examples.GuardedNamedPorts.Assembly
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy

/-! Prove each optional gadget locally on both authored machines and both guard outcomes.
Its fixed borrowed port, physical execution and immediate primitive admission are exported
once for reuse by the enclosing batch. The source relation retains the actual lexical scope.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Hierarchy
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open GuardedBoundaryAssembly Opaque
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def parentLocals (slow : Bool) := SourceCompletion.arguments (file slow).witness []
  (parent slow).gadget [.lit 1, .lit 0, .lit 2]

def childLocals (slow later : Bool) := ("j", if later then 1 else 0) :: parentLocals slow

def childStart (slow later : Bool) := startNs slow + (if later then 1 else 0) * period slow

def childArgs : List FormalRV.QEC.Parametric.IdxExpr :=
  [.add (.var "q") (.var "j"), .var "base"]

def namedChild (slow later : Bool) := (GuardedNamedInterface.infer (file slow).gadgets
  (file slow).witness (childLocals slow later) (specs slow) 0 (childStart slow later)
  "optional" childArgs ⟨.lit 0, .ns⟩).get (by
    cases slow <;> cases later <;> decide +kernel)

theorem resolved_child (slow later : Bool) :
    (namedChild slow later).gadget = (file slow).gadgets[0]'(by cases slow <;> decide +kernel) := by
  cases slow <;> cases later <;> decide +kernel

def childInventory (slow later : Bool) := SystemPotentialSSA.executionInventory (file slow).gadgets
  (file slow).witness 0
  (envOf (SourceCompletion.arguments (file slow).witness (childLocals slow later)
    (namedChild slow later).gadget childArgs ++ (file slow).witness))
  (SourceCompletion.start (file slow).witness (childLocals slow later) (childStart slow later)
    ⟨.lit 0, .ns⟩) (namedChild slow later).gadget.body

def childEvents (slow later chosen : Bool) := (childInventory slow later).take 1 ++
  (if chosen then (childInventory slow later).drop 1 else [])

def childOps (slow later chosen : Bool) := (namedChild slow later).potential.ops.take 1 ++
  (if chosen then (namedChild slow later).potential.ops.drop 1 else [])

theorem child_reified (slow later chosen : Bool) :
    Reifies (childEvents slow later chosen) (childOps slow later chosen) := by
  have takeFirst {trace : List Event} {raw : List SysOp} (proof : Reifies trace raw) :
      Reifies (trace.take 1) (raw.take 1) := by
    cases proof with
    | nil => exact .nil
    | cons closed rest => exact .cons closed .nil
  have full := (namedChild slow later).potential.exact
  cases chosen
  · simpa only [childEvents, childOps, Bool.false_eq_true, if_false, List.append_nil]
      using takeFirst full
  · simpa only [childEvents, childOps, if_true, List.take_append_drop] using full

def childBlock (slow later chosen : Bool) : Block (timing slow) (env slow)
    (VerifiedResources.factoryDemand []) (childEvents slow later chosen) where
  entries := (childOps slow later chosen).map Entry.primitive
  reifies := by
    simpa only [List.flatMap_map, Entry.group, PrimitiveServiceGroups.group,
      List.flatMap_singleton']
      using child_reified slow later chosen

def selector : SysOp where
  kind := .pauliFrameUpdate
  qubits := []
  startAt := ⟨.lit 0, .ns⟩
  reads := [⟨.var "base", .var "base", .c⟩]

def pulse (slow : Bool) : SysOp where
  kind := .gate1q 0
  qubits := [Site.dataAt (.var "q")]
  startAt := ⟨.lit (if slow then 800 else 250), .ns⟩

def childScope (slow later : Bool) := SourceCompletion.arguments (file slow).witness
  (childLocals slow later) (namedChild slow later).gadget childArgs ++ (file slow).witness

def childBegin (slow later : Bool) := SourceCompletion.start (file slow).witness
  (childLocals slow later) (childStart slow later) ⟨.lit 0, .ns⟩

theorem child_shape (slow later : Bool) : (namedChild slow later).gadget.body =
    .seq (.op selector) (.guard [⟨.var "base", .var "base", .c⟩] (.op (pulse slow))) := by
  rw [resolved_child]
  cases slow <;> decide +kernel

theorem child_events_shape (slow later chosen : Bool) : childEvents slow later chosen =
    [⟨envOf (childScope slow later), childBegin slow later, selector⟩] ++
      (if chosen then [⟨envOf (childScope slow later), childBegin slow later, pulse slow⟩]
        else []) := by
  simp [childEvents, childInventory, child_shape, SystemPotentialSSA.executionInventory,
    SystemPotentialSSA.inventory, childScope, childBegin]

theorem child_ops_shape (slow later chosen : Bool) : childOps slow later chosen =
    [instantiateOp (childScope slow later) (childBegin slow later) selector] ++
      (if chosen then [instantiateOp (childScope slow later) (childBegin slow later) (pulse slow)]
        else []) := by
  cases slow <;> cases later <;> cases chosen <;> decide +kernel

theorem child_source (slow later chosen : Bool) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 0
      (SourceCompletion.arguments (file slow).witness (childLocals slow later)
        (namedChild slow later).gadget childArgs)
      (SourceCompletion.start (file slow).witness (childLocals slow later)
        (childStart slow later) ⟨.lit 0, .ns⟩)
      (namedChild slow later).gadget.body (childEvents slow later chosen)
      (childBlock slow later chosen).entries := by
  change GuardedBoundaryHierarchy.Layout _ _ _ _ _ _ _ _ _ _
    ((childOps slow later chosen).map Entry.primitive)
  rw [child_shape, child_events_shape, child_ops_shape]
  cases chosen
  · simp only [Bool.false_eq_true, if_false, List.append_nil, List.map_cons, List.map_nil]
    refine .sequence (.primitive ?_) (.skipped ?_) <;>
      cases slow <;> cases later <;> decide +kernel
  · simp only [if_true, List.map_append, List.map_cons, List.map_nil]
    refine .sequence (.primitive ?_) (.taken ?_ (.primitive ?_)) <;>
      cases slow <;> cases later <;> decide +kernel

def childImplementation (slow later chosen : Bool) :
    Implementation (timing slow) (env slow) (VerifiedResources.factoryDemand [])
      (namedChild slow later).inferred.interface (entryProtocol slow)
      (childEvents slow later chosen) where
  body := {
    ops := childOps slow later chosen
    reifies := child_reified slow later chosen
    execution := {
      memoryAfter := (Lifetimes.run (timing slow) (env slow) (childOps slow later chosen)
        (Lifetimes.initial (namedChild slow later).inferred.interface.borrowed)).get (by
          cases slow <;> cases later <;> cases chosen <;> decide +kernel)
      protocolAfter := (Protocol.run (timing slow) (env slow) (childOps slow later chosen)
        (entryProtocol slow)).get (by
          cases slow <;> cases later <;> cases chosen <;> decide +kernel)
      lifetime := by cases slow <;> cases later <;> cases chosen <;> decide +kernel
      protocol := by cases slow <;> cases later <;> cases chosen <;> decide +kernel
      peakBound := by cases slow <;> cases later <;> cases chosen <;> decide +kernel } }
  services := by cases slow <;> cases later <;> cases chosen <;> decide +kernel
  footprint := by cases slow <;> cases later <;> cases chosen <;> decide +kernel
  noBorrowedRelease := by cases slow <;> cases later <;> cases chosen <;> decide +kernel
  validReturn := by cases slow <;> cases later <;> cases chosen <;> decide +kernel

def childReceipt (slow later chosen : Bool) := (GuardedBoundaryParents.check
  (childBlock slow later chosen) (childImplementation slow later chosen)).get (by
    cases slow <;> cases later <;> cases chosen <;> decide +kernel)

#verify_clean namedChild
#verify_clean resolved_child
#verify_clean child_reified
#verify_clean child_shape
#verify_clean child_events_shape
#verify_clean child_ops_shape
#verify_clean child_source
#verify_clean childImplementation
#verify_clean childReceipt
end FormalRV.Examples.GuardedNamedPorts.Hierarchy
