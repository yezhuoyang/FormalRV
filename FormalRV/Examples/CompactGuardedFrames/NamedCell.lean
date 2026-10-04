import FormalRV.Examples.CompactGuardedFrames.CellResources
import FormalRV.QParamSpecSys.Guarded.GuardedClosedEnvironment
import FormalRV.QParamSpecSys.Guarded.GuardedNamedInterface

/-! Bind the saved local guarded proof to the actual named source and resource clauses.
All identities and absolute epochs remain parametric. Only the six-instruction potential
inventory is inspected for the fixed boundary; actual execution keeps its chosen guard path.
-/
namespace FormalRV.Examples.CompactGuardedFrames.NamedCell
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open Materialize SystemInstrumentTrace SystemInstrumentPaths
open SourceSSA (Variant)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def specs (variant : Variant) :=
  ParametricCallAssembly.namedExpressions (Specifications.expressions variant)

def implementation (n q slot time : Nat) (chosen : Bool) :
    GuardedCallInterface.Implementation CellResources.timing (SourceSSA.scope n)
      (VerifiedResources.factoryDemand []) (CellResources.interface q slot time)
      (Protocol.initial []) (CellResources.events n q slot time chosen) :=
  GuardedClosedEnvironment.implementation
    (CellResources.implementation n q slot time chosen) (by cases chosen <;> rfl)

theorem returned (n q slot time : Nat) (chosen : Bool) :
    (implementation n q slot time chosen).summary =
      (CellResources.interface q slot time).summary [] :=
  CellResources.returns_no_private n q slot time chosen

def inferred (n q slot time : Nat) :
    GuardedInterfaceInference.Certificate (SourceSSA.scope n)
      (CellResources.ops q slot time true) (CellResources.window time) 2 where
  interface := CellResources.interface q slot time
  window := rfl
  inputs := by
    simp [GuardedInterfaceInference.borrowed, BorrowedInference.infer, BorrowedInference.scan,
      BorrowedInference.join, BorrowedInference.leaf, CellResources.ops, CellResources.measure,
      CellResources.decode, CellResources.selector, CellResources.allocate, CellResources.pulse,
      CellResources.release, CellResources.site, CellResources.band, CellResources.interface,
      LifetimeFrame.opened, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
    rfl
  privateOrigins := by
    simp [GuardedInterfaceInference.privateKeys, BorrowedInference.infer, BorrowedInference.scan,
      BorrowedInference.join, BorrowedInference.leaf, CellResources.ops, CellResources.measure,
      CellResources.decode, CellResources.selector, CellResources.allocate, CellResources.pulse,
      CellResources.release, CellResources.site, CellResources.band, CellResources.interface,
      LifetimeFrame.opened, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
    rfl
  budget := rfl
  valid := by
    have valid := (implementation n q slot time true).validReturn
    change (implementation n q slot time true).summary.valid = true at valid
    rwa [returned] at valid
  boundary := by
    apply List.all_eq_true.mpr
    intro op member
    simp only [GuardedCallContracts.respects, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mp (implementation n q slot time true).footprint op member,
      List.all_eq_true.mp (implementation n q slot time true).noBorrowedRelease op member⟩

def certificate (variant : Variant) (n q slot time : Nat) :
    GuardedNamedInterface.Certificate (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) [] (specs variant) 0 0 "guardedCell"
      [.lit q, .lit slot] ⟨.lit time, .ns⟩ where
  gadget := SourceSSA.cell
  found := by rw [SourceSSA.gadgets_same]; rfl
  closed := rfl
  spanClosed := rfl
  fieldsClosed := by cases variant <;> rfl
  potential := {
    ops := CellResources.ops q slot time true
    exact := by
      change Reifies (CellResources.events n q slot (0 + time) true) _
      simpa only [Nat.zero_add] using CellResources.reifies n q slot time true }
  budget := ⟨2, 3500⟩
  namedBudget := by cases variant <;> rfl
  profile := CellResources.profile
  namedProfile := by cases variant <;> rfl
  returned := 0
  namedReturn := by cases variant <;> rfl
  duration := Nat.le_refl _
  inferred := {
    interface := CellResources.interface q slot time
    window := by
      simp [CellResources.interface, CellResources.window, SourceCompletion.start,
        SourceCompletion.span, Time.toNs, nexpr_eval]
      rfl
    inputs := (inferred n q slot time).inputs
    privateOrigins := (inferred n q slot time).privateOrigins
    budget := rfl
    valid := (inferred n q slot time).valid
    boundary := (inferred n q slot time).boundary }

theorem interface_exact (variant : Variant) (n q slot time : Nat) :
    (certificate variant n q slot time).inferred.interface =
      CellResources.interface q slot time := rfl

#verify_clean implementation
#verify_clean returned
#verify_clean inferred
#verify_clean certificate
#verify_clean interface_exact
end FormalRV.Examples.CompactGuardedFrames.NamedCell
