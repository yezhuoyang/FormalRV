import FormalRV.Examples.CompilerExport.ParametricRotationScope
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Compile.FileCertificate.DynamicFileCoverage

/-! The common quantum certificate producer accepts the actual exported rotation loop for
every natural trip count and symbolic exponent, using local replay and uniform scope proofs. -/
namespace FormalRV.CompilerExportTests.ParametricRotationCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def inventory : List GroundFactor := [("LogicData", 0, 0, .z)]
def place : Placement := fun _ slot ↦ slot
def mapping (i : Fin 1) : Option (Fin (code.k * (addresses inventory).length)) :=
  InventoryLogicalLayout.coordinate code.k inventory ("LogicData", i.val, 0)

theorem actions (count exponent : Nat) :
    (GuardedTargetExecution.atoms (tree count exponent)).all
      (DynamicFileStructure.checkAction code 9 place inventory) = true := by
  have aux (indices : List Nat) :
      (GuardedTargetExecution.atoms (GuardedTargetExecution.sequence
        (indices.map (bodyTree exponent)))).all
          (DynamicFileStructure.checkAction code 9 place inventory) = true := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        change (DynamicFileStructure.checkAction code 9 place inventory
          (.rotation (request exponent i)) && _) = true
        have h : DynamicFileStructure.checkAction code 9 place inventory
            (.rotation (request exponent i)) = true := by
          change DynamicFileStructure.checkAction code 9 place inventory
            (.rotation (request 0 0)) = true
          decide +kernel
        rw [h, Bool.true_and]
        exact ih
  simpa [tree, GuardedTargetExecution.atoms] using! aux (List.range count)

theorem canonical (count exponent : Nat) :
    CanonicalPreparation.check 1 1 (expanded count exponent) = true := by
  have aux (indices : List Nat) : CanonicalPreparation.check 1 1
      (SourceExecution.sequence (indices.map (fun i ↦ SourceExecution.Action.leaf
        (context count exponent i) (.ppmRot false [⟨.lit 0, .z, .q⟩]
          (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))))) = true := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        change (true && _) = true
        exact ih
  simpa [expanded, source, ParametricRotationLoop.source, SourceExecution.expand,
    SourceExecution.expandBody, CheckedExecution.sourceContext, environment, context,
    Instrument.Context.index, nexpr_eval,
    Nat.zero_add, Nat.sub_zero] using! aux (List.range count)

theorem generated (count exponent : Nat) :
    (DynamicFileQuantum.certify source target (environment count exponent)
      rfl 9 1 1 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete source target (environment count exponent)
    rfl 9 1 1 place inventory 256 8 256
    (code := code) (body := source.progBody.getD .nop)
    (tree := tree count exponent) (mapping := mapping)
  · rw [header]
    rfl
  · rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · rfl
  · exact target_expanded count exponent
  · exact plan count exponent
  · exact scope count exponent
  · decide +kernel
  · exact actions count exponent
  · exact (show source.progQubits = some (.lit 1) from rfl)
  · change 0 + 1 ≤ 1
    decide +kernel
  · decide +kernel
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · exact canonical count exponent
  · change ∀ i, CursorLogicalLayout.resolve code 1 inventory
      (cursor 0 0).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

private def acceptedValue {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : α := by
  cases result with
  | ok value => exact value
  | error message => simp [Except.isOk, Except.toBool] at accepted

def certificate (count exponent : Nat) :
    DynamicFileQuantum.Certificate source target (environment count exponent)
      9 1 1 place inventory 256 8 256 :=
  acceptedValue (DynamicFileQuantum.certify source target (environment count exponent)
    rfl 9 1 1 place inventory 256 8 256) (generated count exponent)

#verify_clean actions
#verify_clean canonical
#verify_clean generated
#verify_clean certificate

end FormalRV.CompilerExportTests.ParametricRotationCertificate
