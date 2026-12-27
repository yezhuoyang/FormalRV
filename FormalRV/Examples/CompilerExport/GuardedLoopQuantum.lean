import FormalRV.Examples.CompilerExport.GuardedLoopScope
import FormalRV.Compile.Register.FlatAncillaLayout
import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.FileCertificate.CertifiedFuel
import FormalRV.Compile.Register.PreparationLayoutComplete
import FormalRV.Compile.FileCertificate.PhysicalActionRequirements

/-! Uniform whole-file quantum certification of the actual mixed preparation/surgery loop.
All dimensions, fresh allocations and branch-dependent active ports are checked symbolically. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Loop

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def inventory (count : Nat) := FlatAncillaLayout.inventory "LogicalAncilla" (count * 2)
def place := FlatAncillaLayout.place

theorem preparation (count slot : Nat) (bound : slot < count * 2) (species : MagicSpecies)
    (single : PreparationExecution.arity species = 1) :
    PreparationDeliveryLayout.check code (count * 2) place (inventory count) species
      "LogicalAncilla" (slot, slot + 1) = true := by
  apply PreparationLayoutComplete.checked code
    (FlatAncillaLayout.inventory_valid "LogicalAncilla" (count * 2))
    species "LogicalAncilla" (slot, slot + 1) (by decide) (by decide) (by simp [single])
  intro block hb
  have zero : block = 0 := by rw [single] at hb; omega
  subst block
  exact (FlatAncillaLayout.member "LogicalAncilla" (count * 2) _).mpr
    ⟨rfl, by simpa using! bound⟩

theorem measurement (count slot : Nat) (bound : slot < count * 2) :
    AddressedExecution.checkAction code (count * 2) place (inventory count)
      [("LogicalAncilla", slot, 0, .z)] = true := by
  apply AddressedActionComplete.checked code (by decide +kernel)
    (FlatAncillaLayout.inventory_valid "LogicalAncilla" (count * 2))
  · simp [code, target]
  · intro a ha
    have eq : a = ("LogicalAncilla", slot) := by simpa [addresses, address] using! ha
    subst a
    exact (FlatAncillaLayout.member "LogicalAncilla" (count * 2) _).mpr ⟨rfl, bound⟩
  · simp

theorem action_requirements (count : Nat) :
    PhysicalActionRequirements.All code (inventory count) (tree count) := by
  have prep (slot : Nat) (bound : slot < count * 2) (species : MagicSpecies)
      (single : PreparationExecution.arity species = 1) :
      PhysicalActionRequirements.Leaf code (inventory count)
        (.preparation species "LogicalAncilla" (slot, slot + 1)) := by
    refine ⟨by decide, by decide, by simp [single], ?_⟩
    intro block hb
    have zero : block = 0 := by rw [single] at hb; omega
    subst block
    exact (FlatAncillaLayout.member "LogicalAncilla" (count * 2) _).mpr
      ⟨rfl, by simpa using! bound⟩
  have meas (slot : Nat) (bound : slot < count * 2) :
      PhysicalActionRequirements.Operands code (inventory count)
        [("LogicalAncilla", slot, 0, .z)] := by
    constructor
    · simp [code, target]
    · intro a ha
      have eq : a = ("LogicalAncilla", slot) := by simpa [addresses, address] using! ha
      subst a
      exact (FlatAncillaLayout.member "LogicalAncilla" (count * 2) _).mpr ⟨rfl, bound⟩
    · simp
  change PhysicalActionRequirements.All code (inventory count)
    (GuardedTargetExecution.sequence ((List.range count).map (bodyTree count))) ∧ True
  refine ⟨PhysicalActionRequirements.sequence code (inventory count) _ ?_, trivial⟩
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have ib := List.mem_range.mp hi
  have hp := prep (i * 2) (by omega) .tState rfl
  have hy := prep (i * 2 + 1) (by omega) .yState rfl
  have hm := meas (i * 2) (by omega)
  simpa [PhysicalActionRequirements.All, PhysicalActionRequirements.Leaf, bodyTree,
    GuardedCycle.targetBody, factors, Nat.add_assoc] using!
      And.intro hp (And.intro hm (And.intro (And.intro hy True.intro) True.intro))

theorem actions (count : Nat) : (GuardedTargetExecution.atoms (tree count)).all
    (DynamicFileStructure.checkAction code (count * 2) place (inventory count)) = true :=
  PhysicalActionRequirements.all_checked code (by decide +kernel)
    (FlatAncillaLayout.inventory_valid "LogicalAncilla" (count * 2))
    (tree count) (action_requirements count)

def rankWitness : CodeRankCertificate.Witness code :=
  { rank := 0, basisIndex := Fin.elim0, dual := Fin.elim0, coefficients := Fin.elim0 }

def rankCertificate : CodeRankCertificate.Certificate code :=
  ⟨rankWitness, by decide +kernel⟩

theorem generated (count : Nat) :
    (DynamicFileQuantum.certify source target (environment count) rfl (count * 2) 0 1
      place (inventory count) 128 8 128).isOk = true := by
  apply DynamicFileCoverage.complete source target (environment count) rfl (count * 2) 0 1
    place (inventory count) 128 8 128
    (code := code) (body := source.progBody.getD .nop) (tree := tree count)
    (mapping := fun _ ↦ none)
  · rw [header]; rfl
  · rfl
  · decide +kernel
  · exact rankCertificate.signed_consistent
  · exact rankCertificate.rank_correct
  · rfl
  · exact target_expanded count
  · exact plan count
  · exact scope count
  · exact FlatAncillaLayout.inventory_layout "LogicalAncilla" (count * 2)
  · exact actions count
  · exact (show source.progQubits = some (.lit 0) from rfl)
  · change 0 + 0 ≤ 0; decide
  · decide
  · change "LogicData" ≠ "LogicalAncilla"; decide
  · exact canonical count
  · intro i
    exact (CursorLogicalLayout.resolve_unbound _ _ _ _ _).mpr rfl
  · intro i j k hi
    cases hi

private def acceptedValue {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : α := by
  cases result with
  | ok value => exact value
  | error message => simp [Except.isOk, Except.toBool] at accepted

def certificate (count : Nat) := acceptedValue
  (DynamicFileQuantum.certify source target (environment count) rfl (count * 2) 0 1
    place (inventory count) 128 8 128) (generated count)

theorem correct (count budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate count).inputWidth) :
    let cert := certificate count
    let start : GuardedObservation.State (Density (count * 2)) :=
      ⟨DynamicFileStructure.initialCursor (environment count),
        ⟨EncodingIsometry.encodeDensity cert.encoder ρ, outcomes⟩⟩
    let outputs := cert.structural.replay.plan.run (CursorFileExecution.leaf cert.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf cert.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext (environment count)) target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext (environment count)) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity cert.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 0)
        (sourceWidth := 1) cert.structural initial)) :=
  CertifiedFuel.correct (certificate count) budget fuel hb hf initial outcomes ρ

#verify_clean preparation
#verify_clean measurement
#verify_clean action_requirements
#verify_clean actions
#verify_clean rankCertificate
#verify_clean generated
#verify_clean correct

end FormalRV.CompilerExportTests.GuardComposition.Loop
