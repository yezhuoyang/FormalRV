import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Examples.CompilerExport.InjectionAxisFixtures
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Descent.CoherentPPM

/-! Repeated and cancelling axes from the actual OCaml compiler use the common quantum producer. -/
namespace FormalRV.CompilerExportTests.InjectionAxisCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def code := CodeRankControls.surface3

def axis (cancel : Bool) : List PFactorS :=
  if cancel then [⟨.lit 0, .z, .q⟩, ⟨.lit 0, .z, .q⟩]
  else [⟨.lit 0, .z, .q⟩, ⟨.lit 0, .z, .q⟩, ⟨.lit 0, .z, .q⟩]

def source (cancel negative : Bool) := if cancel then (if negative then TdgCancelled.source else
  TCancelled.source)
  else (if negative then TdgRepeated.source else TRepeated.source)

def target (cancel negative : Bool) := if cancel then (if negative then TdgCancelled.target else
  TCancelled.target)
  else (if negative then TdgRepeated.target else TRepeated.target)

theorem source_capsule (cancel negative : Bool) :
    (source cancel negative).progBody = some
      (injectTRot (.lit 0) (.lit 1) (.lit 2)
        ⟨negative, .lit 3, (axis cancel)⟩) := by
  cases cancel <;> cases negative <;> decide +kernel

def resources (cancel negative : Bool) : Nat := if negative then 3 else 2

def sourceWidth (cancel negative : Bool) := 3 + resources cancel negative

def width (cancel negative : Bool) := 9 * sourceWidth cancel negative

def inventory (cancel negative : Bool) : List GroundFactor :=
  (List.range 3).map (fun i ↦ ("LogicData", i, 0, .z)) ++
    (List.range (resources cancel negative)).map (fun i ↦ ("LogicalAncilla", i, 0, .z))

def place : Placement := fun address slot ↦
  9 * (if address.1 = "LogicData" then address.2 else 3 + address.2) + slot

def expansion (cancel negative : Bool) := GuardedTargetExecution.expand
  (target cancel negative).gadgets 256 8 {} (target cancel negative).body.spine

theorem accepted (cancel negative : Bool) : (expansion cancel negative).toOption.isSome = true := by
  cases cancel <;> cases negative <;> decide +kernel

def tree (cancel negative : Bool) :=
  (expansion cancel negative).toOption.get (accepted cancel negative)

theorem target_expanded (cancel negative : Bool) :
    GuardedTargetExecution.expand (target cancel negative).gadgets 256 8 {}
      (target cancel negative).body.spine = .ok (tree cancel negative) := by
  have h := accepted cancel negative
  change expansion cancel negative = .ok (tree cancel negative)
  cases he : expansion cancel negative with
  | error e => rw [he] at h; change false = true at h; cases h
  | ok action => simp only [tree, he]; rfl

def expanded (cancel negative : Bool) := SourceExecution.expand (source cancel negative).gadgets 8
  (CheckedExecution.sourceContext {}) ((source cancel negative).progBody.getD .nop)

theorem matched (cancel negative : Bool) :
    (DynamicReplayProducer.certifyAll code (target cancel negative).mergedDecls
      [DynamicFileStructure.initialCursor {}] (expanded cancel negative) (tree cancel
        negative)).isSome =
        true := by
  cases cancel <;> cases negative <;> decide +kernel

def replay (cancel negative : Bool) :=
  (DynamicReplayProducer.certifyAll code (target cancel negative).mergedDecls
    [DynamicFileStructure.initialCursor {}] (expanded cancel negative) (tree cancel negative)).get
      (matched cancel negative)

def mapping (cancel negative : Bool) (i : Fin (sourceWidth cancel negative)) :
    Option (Fin (code.k * (addresses (inventory cancel negative)).length)) :=
  if i.val < 3 then InventoryLogicalLayout.coordinate code.k (inventory cancel negative)
    ("LogicData", i.val, 0) else none

theorem generated (cancel negative : Bool) :
    (DynamicFileQuantum.certify (source cancel negative) (target cancel negative) {} rfl (width
      cancel negative)
      3 (sourceWidth cancel negative) place (inventory cancel negative) 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete (source cancel negative) (target cancel negative) {} rfl (width
    cancel negative)
    3 (sourceWidth cancel negative) place (inventory cancel negative) 256 8 256
    (code := code) (body := (source cancel negative).progBody.getD .nop) (tree := tree cancel
      negative)
    (mapping := mapping cancel negative)
  · cases cancel <;> cases negative <;> decide +kernel
  · cases cancel <;> cases negative <;> rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · cases cancel <;> cases negative <;> rfl
  · exact target_expanded cancel negative
  · exact (replay cancel negative).plan
  · cases cancel <;> cases negative <;> decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel
  · exact (show (source cancel negative).progQubits = some (.lit 3) by cases cancel <;> cases
    negative <;> rfl)
  · decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel
  · decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel
  · cases cancel <;> cases negative <;> decide +kernel

def certificate (cancel negative : Bool) :=
  (DynamicFileQuantum.certify (source cancel negative) (target cancel negative) {} rfl (width cancel
    negative)
    3 (sourceWidth cancel negative) place (inventory cancel negative) 256 8 256).toOption.get
      (by
        have h := generated cancel negative
        cases he : DynamicFileQuantum.certify (source cancel negative) (target cancel negative) {}
          rfl
            (width cancel negative) 3 (sourceWidth cancel negative) place (inventory cancel
              negative) 256 8 256 <;>
          simp [he, Except.isOk, Except.toBool, Except.toOption] at *)

theorem declared_input (cancel negative : Bool) : (certificate cancel negative).inputWidth = 3 := by
  have hs : (source cancel negative).progQubits = some (.lit 3) := by cases cancel <;> cases
    negative <;> rfl
  have hd := Option.some.inj ((certificate cancel negative).declared_eq.symm.trans hs)
  change (certificate cancel negative).declared.eval [] [] = 3
  rw [hd]
  rfl

noncomputable def outputs (cancel negative : Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate cancel negative).inputWidth) :=
  (certificate cancel negative).structural.replay.plan.run
    (CursorFileExecution.leaf (certificate cancel negative).structural)
    ⟨DynamicFileStructure.initialCursor {},
      ⟨EncodingIsometry.encodeDensity (certificate cancel negative).encoder ρ, outcomes⟩⟩

noncomputable def observed (cancel negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate cancel negative).inputWidth)
      :=
  (outputs cancel negative outcomes ρ).map (CursorFileExecution.observation (dataCapacity := 3)
    (sourceWidth := sourceWidth cancel negative) (certificate cancel negative).structural initial)

theorem target_execution (cancel negative : Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate cancel negative).inputWidth) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf (certificate cancel
      negative).structural)
      (target cancel negative).gadgets 256 8 (CheckedExecution.targetContext {}) (target cancel
        negative).body
        ⟨EncodingIsometry.encodeDensity (certificate cancel negative).encoder ρ, outcomes⟩ =
      .ok ((outputs cancel negative outcomes ρ).map GuardedObservation.State.physical) :=
  ((certificate cancel negative).correct (fun _ _ ↦ false) outcomes ρ).1

theorem source_execution (cancel negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate cancel negative).inputWidth)
      :
    Instrument.eval (CanonicalPreparation.sourceLeaf 3 (sourceWidth cancel negative))
      (source cancel negative).gadgets 8 (CheckedExecution.sourceContext {})
        ((source cancel negative).progBody.getD .nop)
          ⟨EncodingIsometry.encodeDensity (certificate cancel negative).sourceEncoder ρ, initial⟩ =
      .ok (((certificate cancel negative).structural.replay.plan.run
        (CursorFileExecution.leaf (certificate cancel negative).structural)
        ⟨DynamicFileStructure.initialCursor {},
          ⟨EncodingIsometry.encodeDensity (certificate cancel negative).encoder ρ, outcomes⟩⟩).map
            (CursorFileExecution.observation (dataCapacity := 3)
              (sourceWidth := sourceWidth cancel negative) (certificate cancel negative).structural
                initial)) :=
  ((certificate cancel negative).correct initial outcomes ρ).2.1

open scoped ComplexOrder in
theorem probabilities (cancel negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate cancel negative).inputWidth)
    (positive : ρ.PosSemidef) (unit : Matrix.trace ρ = 1) :
    (∀ next ∈ observed cancel negative initial outcomes ρ, next.quantum.PosSemidef) ∧
    ((observed cancel negative initial outcomes ρ).map (fun next ↦ Matrix.trace next.quantum)).sum =
      1 ∧
    ∀ event : (CReg → Nat → Bool) → Bool,
      0 ≤ ExecutionObservation.eventWeight event (observed cancel negative initial outcomes ρ) ∧
        ExecutionObservation.eventWeight event (observed cancel negative initial outcomes ρ) ≤ 1 :=
  DynamicFileProbability.normalized (certificate cancel negative) initial outcomes ρ positive unit

#verify_clean accepted
#verify_clean target_expanded
#verify_clean matched
#verify_clean source_capsule
#verify_clean generated
#verify_clean certificate
#verify_clean declared_input
#verify_clean target_execution
#verify_clean source_execution
#verify_clean probabilities

end FormalRV.CompilerExportTests.InjectionAxisCertificate
