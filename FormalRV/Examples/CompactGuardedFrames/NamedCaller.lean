import FormalRV.Examples.CompactGuardedFrames.NamedHierarchy
import FormalRV.Examples.CompactGuardedFrames.SourceChoices
import FormalRV.QParamSpecSys.Guarded.GuardedHierarchyOccurrences

/-! Compose exact named gadget occurrences through the emitted symbolic loop. Each selected
entry retains its local implementation and recursive receipt. The construction works for
every count and guard choice on all six machine variants, without unrolling a witness.
-/
namespace FormalRV.Examples.CompactGuardedFrames.NamedCaller
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open Materialize SystemInstrumentTrace SystemInstrumentPaths
open GuardedBoundaryAssembly GuardedBoundaryHierarchy
open SourceSSA (Variant period delay)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def rowBody (variant : Variant) : SysProg :=
  .seq (.call "guardedCell" [.lit 0, .mul (.lit 2) (.var "i")] ⟨.lit 0, .ns⟩)
    (.call "guardedCell" [.lit 1, .add (.mul (.var "i") (.lit 2)) (.lit 1)]
      ⟨.lit (delay variant), .ns⟩)

def rowEntries (variant : Variant) (n i : Nat) (choice : Bool × Bool) :
    List (Entry CellResources.timing (SourceSSA.scope n) (VerifiedResources.factoryDemand [])) :=
  [.call (NamedCell.implementation n 0 (2 * i) (i * period variant) choice.1),
    .call (NamedCell.implementation n 1 (2 * i + 1)
      (i * period variant + delay variant) choice.2)]

theorem row (variant : Variant) (n i : Nat) (choice : Bool × Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 1 [("i", i)]
      (i * period variant) (rowBody variant) (SourceChoices.rowEvents variant n i choice)
      (rowEntries variant n i choice) := by
  apply Layout.sequence
    (leftEntries := [.call (NamedCell.implementation n 0 (2 * i) (i * period variant) choice.1)])
    (rightEntries := [.call (NamedCell.implementation n 1 (2 * i + 1)
      (i * period variant + delay variant) choice.2)])
  · apply NamedHierarchy.caller_scope variant n 0 (2 * i) (i * period variant)
      _ _ _ _ rfl _ _ choice.1
    · rfl
    · simp [SourceCompletion.start, Time.toNs, nexpr_eval]
  · apply NamedHierarchy.caller_scope variant n 1 (2 * i + 1)
      (i * period variant + delay variant) _ _ _ _ rfl _ _ choice.2
    · simp [GuardedNamedTransport.values, nexpr_eval, envOf, Nat.mul_comm]
    · rfl

def entries (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :=
  (List.range n).flatMap (fun i ↦ rowEntries variant n i (choices i))

theorem selected (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :
    Layout CellResources.timing (SourceSSA.output variant).gadgets (SourceSSA.globals n)
      (NamedCell.specs variant) (VerifiedResources.factoryDemand []) 1 [] 0
      (SourceSSA.output variant).body
      ((List.range n).flatMap (fun i ↦ SourceChoices.rowEvents variant n i (choices i)))
      (entries variant n choices) := by
  rw [SourceSSA.source_shape]
  apply Layout.loop rfl
  change Trips _ _ _ _ _ 1 [] 0 "i" 0 (period variant) (rowBody variant) (List.range n) _ _
  apply GuardedHierarchyOccurrences.selected
  intro i _
  simpa only [Nat.zero_add] using row variant n i (choices i)

def block (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :
    Block CellResources.timing (SourceSSA.scope n) (VerifiedResources.factoryDemand [])
      ((List.range n).flatMap (fun i ↦ SourceChoices.rowEvents variant n i (choices i))) :=
  (selected variant n choices).block

theorem every_path (variant : Variant) (n : Nat) :
    GuardedBoundaryHierarchy.Contract CellResources.timing (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) (NamedCell.specs variant) (VerifiedResources.factoryDemand [])
      1 [] 0 (SourceSSA.output variant).body := by
  intro trace permitted
  obtain ⟨choices, rfl⟩ := SourceChoices.every_path variant n trace permitted
  exact ⟨_, selected variant n choices⟩

#verify_clean row
#verify_clean selected
#verify_clean block
#verify_clean every_path
end FormalRV.Examples.CompactGuardedFrames.NamedCaller
