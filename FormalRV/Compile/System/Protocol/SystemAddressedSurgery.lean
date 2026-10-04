import FormalRV.Compile.System.Protocol.SystemSurgeryRun
import FormalRV.Compile.Code.AddressedPauliMatrix

/-!
An ideal surgery rule for the actual finite order of recognized parent-check words.
All branch maps are the existing `SystemSurgeryRun` instruments. Parent words may repeat and
retain their supplied order; each must be a parent of the checked addressed interpretation.
The input state's two-sided codespace membership makes those extractions harmless on the branch.

This does not establish extraction coverage, noise suppression, source/physical address binding,
or a primitive implementation correspondence. The actual caller must supply the recognized
plan, its exact observables, and the equality with the addressed source observable.
-/

namespace FormalRV.Compile.SystemAddressedSurgery

open FormalRV.Framework.PauliSem
open FormalRV.PauliRotation
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open SystemSurgery SystemSurgeryRun SignedPauliMatrix

/-- Keep the exact check/word pairing and the exact order of the supplied parent words. -/
theorem parent_agreement (width : Nat) (layout : Layout) (checks : List Check)
    (parentWords : List PauliString)
    (recognized : List.Forall₂ (fun check word ↦
      AddressedPauliMatrix.realAtWidth width word ∧
        check.observable width layout false = some word) checks parentWords) :
    List.Forall₂ (ParentAgrees width layout) checks (parentWords.map (signedMatrix width)) := by
  apply List.forall₂_map_right_iff.mpr
  apply recognized.imp
  intro check word facts
  exact parent_agrees_observable width layout check word facts.1.1 facts.1.2 facts.2

/-- Observable alignment supplies complete pair and parent branch maps to the existing run rule. -/
theorem run_eq_canonical (width : Nat) (layout : Layout) (actual : Plan)
    (logical : PauliString) (parentWords : List PauliString)
    (logicalValid : AddressedPauliMatrix.realAtWidth width logical)
    (pairs : ∀ pair ∈ actual.preceding ++ [actual.finalPair],
      pair.1.observable width layout true = some (connection logical) ∧
        pair.2.observable width layout true = some (bare width))
    (parents : List.Forall₂ (fun check word ↦
      AddressedPauliMatrix.realAtWidth width word ∧
        check.observable width layout false = some word) actual.parents parentWords)
    (ρ : AddressedPauliMatrix.Density width) (b : Bool) :
    run width layout actual ρ b = some (runRepeatedThenParents
      (parentWords.map (signedMatrix width)) actual.preceding.length
      (signedMatrix width logical) ρ b) := by
  have aligned : ∀ pair ∈ actual.preceding ++ [actual.finalPair],
      PairAgrees width layout (signedMatrix width logical) pair := by
    intro pair member
    exact pair_agrees_observable width layout pair logical logicalValid.1 logicalValid.2
      (pairs pair member).1 (pairs pair member).2
  exact SystemSurgeryRun.run_eq_canonical width layout actual (signedMatrix width logical) ρ
    (parentWords.map (signedMatrix width)) b
    (fun pair member ↦ aligned pair (List.mem_append_left _ member))
    (aligned actual.finalPair (by simp))
    (parent_agreement width layout actual.parents parentWords parents)

/-- The finite addressed quantum check supplies every matrix law used by the canonical theorem. -/
theorem run_eq_source (width : Nat) (layout : Layout) (actual : Plan)
    (d : AddressedPauliMatrix.Interpretation) (logical : PauliString)
    (parentWords : List PauliString)
    (quantum : AddressedPauliMatrix.quantumCheck width d = true)
    (logicalValid : AddressedPauliMatrix.realAtWidth width logical)
    (sourceObservable : signedMatrix width logical = AddressedPauliMatrix.observable width d)
    (pairs : ∀ pair ∈ actual.preceding ++ [actual.finalPair],
      pair.1.observable width layout true = some (connection logical) ∧
        pair.2.observable width layout true = some (bare width))
    (parents : List.Forall₂ (fun check word ↦
      AddressedPauliMatrix.realAtWidth width word ∧
        check.observable width layout false = some word) actual.parents parentWords)
    (declaredParents : ∀ word ∈ parentWords, word ∈ d.parents)
    (ρ : AddressedPauliMatrix.Density width) (b : Bool)
    (state : ∀ word ∈ d.parents, signedMatrix width word * ρ = ρ ∧
      ρ * signedMatrix width word = ρ) :
    run width layout actual ρ b =
      some (projHalf (AddressedPauliMatrix.observable width d) b * ρ *
        projHalf (AddressedPauliMatrix.observable width d) b) := by
  rw [run_eq_canonical width layout actual logical parentWords logicalValid
    pairs parents ρ b, sourceObservable]
  apply congrArg some
  have valid := AddressedPauliMatrix.quantumCheck_plan_valid width d 0
    actual.preceding.length ρ quantum state
  apply runRepeatedThenParents_eq_source _ actual.preceding.length
    (AddressedPauliMatrix.observable width d) ρ valid.1 valid.2.1 b
  intro matrix member
  obtain ⟨word, actualWord, rfl⟩ := List.mem_map.mp member
  exact valid.2.2 (signedMatrix width word)
    (List.mem_map.mpr ⟨word, declaredParents word actualWord, rfl⟩)

#verify_clean parent_agreement
#verify_clean run_eq_canonical
#verify_clean run_eq_source

end FormalRV.Compile.SystemAddressedSurgery
