import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Examples.CompilerExport.GuardedTargetControls
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Descent.CoherentPPM

/-! Complete actual positive/negative T exports use the common dynamic quantum producer.
Declaration coverage supplies the Surface9 encoder without reducing whole-register matrices.
This proves QPPM-to-QEC execution, not yet the source capsule's ideal rotation equation. -/
namespace FormalRV.CompilerExportTests.FullInjectionCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def code := CodeRankControls.surface3

def source (negative : Bool) := if negative then TdgInjection.source else TInjection.source

def target (negative : Bool) := if negative then TdgInjection.target else TInjection.target

theorem source_capsule (negative : Bool) :
    (source negative).progBody = some
      (injectTRot (.lit 0) (.lit 1) (.lit 2)
        ⟨negative, .lit 3, [⟨.lit 0, .z, .q⟩]⟩) := by
  cases negative <;> decide +kernel

def resources (negative : Bool) : Nat := if negative then 3 else 2

def sourceWidth (negative : Bool) := 3 + resources negative

def width (negative : Bool) := 9 * sourceWidth negative

def inventory (negative : Bool) : List GroundFactor :=
  (List.range 3).map (fun i ↦ ("LogicData", i, 0, .z)) ++
    (List.range (resources negative)).map (fun i ↦ ("LogicalAncilla", i, 0, .z))

def place : Placement := fun address slot ↦
  9 * (if address.1 = "LogicData" then address.2 else 3 + address.2) + slot

def tree (negative : Bool) :=
  if negative then GuardedTargetControls.tdgTree else GuardedTargetControls.tTree

def expanded (negative : Bool) := SourceExecution.expand (source negative).gadgets 8
  (CheckedExecution.sourceContext {}) ((source negative).progBody.getD .nop)

theorem matched (negative : Bool) :
    (DynamicReplayProducer.certifyAll code (target negative).mergedDecls
      [DynamicFileStructure.initialCursor {}] (expanded negative) (tree negative)).isSome =
        true := by
  cases negative <;> decide +kernel

def replay (negative : Bool) :=
  (DynamicReplayProducer.certifyAll code (target negative).mergedDecls
    [DynamicFileStructure.initialCursor {}] (expanded negative) (tree negative)).get
      (matched negative)

def mapping (negative : Bool) (i : Fin (sourceWidth negative)) :
    Option (Fin (code.k * (addresses (inventory negative)).length)) :=
  if i.val < 3 then InventoryLogicalLayout.coordinate code.k (inventory negative)
    ("LogicData", i.val, 0) else none

theorem generated (negative : Bool) :
    (DynamicFileQuantum.certify (source negative) (target negative) {} rfl (width negative)
      3 (sourceWidth negative) place (inventory negative) 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete (source negative) (target negative) {} rfl (width negative)
    3 (sourceWidth negative) place (inventory negative) 256 8 256
    (code := code) (body := (source negative).progBody.getD .nop) (tree := tree negative)
    (mapping := mapping negative)
  · cases negative <;> decide +kernel
  · cases negative <;> rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · cases negative <;> rfl
  · cases negative
    · exact GuardedTargetControls.t_expanded
    · exact GuardedTargetControls.tdg_expanded
  · exact (replay negative).plan
  · cases negative <;> decide +kernel
  · cases negative <;> decide +kernel
  · cases negative <;> decide +kernel
  · exact (show (source negative).progQubits = some (.lit 3) by cases negative <;> rfl)
  · decide +kernel
  · cases negative <;> decide +kernel
  · decide +kernel
  · cases negative <;> decide +kernel
  · cases negative <;> decide +kernel
  · cases negative <;> decide +kernel

def certificate (negative : Bool) :=
  (DynamicFileQuantum.certify (source negative) (target negative) {} rfl (width negative)
    3 (sourceWidth negative) place (inventory negative) 256 8 256).toOption.get
      (by
        have h := generated negative
        cases he : DynamicFileQuantum.certify (source negative) (target negative) {} rfl
            (width negative) 3 (sourceWidth negative) place (inventory negative) 256 8 256 <;>
          simp [he, Except.isOk, Except.toBool, Except.toOption] at *)

theorem declared_input (negative : Bool) : (certificate negative).inputWidth = 3 := by
  have hs : (source negative).progQubits = some (.lit 3) := by cases negative <;> rfl
  have hd := Option.some.inj ((certificate negative).declared_eq.symm.trans hs)
  change (certificate negative).declared.eval [] [] = 3
  rw [hd]
  rfl

noncomputable def outputs (negative : Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate negative).inputWidth) :=
  (certificate negative).structural.replay.plan.run
    (CursorFileExecution.leaf (certificate negative).structural)
    ⟨DynamicFileStructure.initialCursor {},
      ⟨EncodingIsometry.encodeDensity (certificate negative).encoder ρ, outcomes⟩⟩

noncomputable def observed (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate negative).inputWidth) :=
  (outputs negative outcomes ρ).map (CursorFileExecution.observation (dataCapacity := 3)
    (sourceWidth := sourceWidth negative) (certificate negative).structural initial)

theorem target_execution (negative : Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate negative).inputWidth) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf (certificate negative).structural)
      (target negative).gadgets 256 8 (CheckedExecution.targetContext {}) (target negative).body
        ⟨EncodingIsometry.encodeDensity (certificate negative).encoder ρ, outcomes⟩ =
      .ok ((outputs negative outcomes ρ).map GuardedObservation.State.physical) :=
  ((certificate negative).correct (fun _ _ ↦ false) outcomes ρ).1

theorem source_execution (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate negative).inputWidth) :
    Instrument.eval (CanonicalPreparation.sourceLeaf 3 (sourceWidth negative))
      (source negative).gadgets 8 (CheckedExecution.sourceContext {})
        ((source negative).progBody.getD .nop)
          ⟨EncodingIsometry.encodeDensity (certificate negative).sourceEncoder ρ, initial⟩ =
      .ok (((certificate negative).structural.replay.plan.run
        (CursorFileExecution.leaf (certificate negative).structural)
        ⟨DynamicFileStructure.initialCursor {},
          ⟨EncodingIsometry.encodeDensity (certificate negative).encoder ρ, outcomes⟩⟩).map
            (CursorFileExecution.observation (dataCapacity := 3)
              (sourceWidth := sourceWidth negative) (certificate negative).structural initial)) :=
  ((certificate negative).correct initial outcomes ρ).2.1

open scoped ComplexOrder in
theorem probabilities (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate negative).inputWidth)
    (positive : ρ.PosSemidef) (unit : Matrix.trace ρ = 1) :
    (∀ next ∈ observed negative initial outcomes ρ, next.quantum.PosSemidef) ∧
    ((observed negative initial outcomes ρ).map (fun next ↦ Matrix.trace next.quantum)).sum = 1 ∧
    ∀ event : (CReg → Nat → Bool) → Bool,
      0 ≤ ExecutionObservation.eventWeight event (observed negative initial outcomes ρ) ∧
        ExecutionObservation.eventWeight event (observed negative initial outcomes ρ) ≤ 1 :=
  DynamicFileProbability.normalized (certificate negative) initial outcomes ρ positive unit

#verify_clean matched
#verify_clean source_capsule
#verify_clean generated
#verify_clean certificate
#verify_clean declared_input
#verify_clean target_execution
#verify_clean source_execution
#verify_clean probabilities

end FormalRV.CompilerExportTests.FullInjectionCertificate
