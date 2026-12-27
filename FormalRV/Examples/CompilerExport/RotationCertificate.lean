import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Compile.Injection.CertifiedRotationInstrument
import FormalRV.Examples.CompilerExport.RotationExpansion

/-!
# A file certificate for the rotation example

For both values of `negative` and of `cancel` and for every exponent, the dynamic file certifier
accepts the exported source and target of the rotation example (`generated`); `certificate` is the
certificate it returns.
-/

namespace FormalRV.CompilerExportTests.RotationCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z), ("LogicData", 2, 0, .z)]

def place : Placement := fun address slot ↦ 9 * address.2 + slot

def mapping (i : Fin 3) : Option (Fin (code.k * (addresses inventory).length)) :=
  InventoryLogicalLayout.coordinate code.k inventory ("LogicData", i.val, 0)

theorem generated (negative cancel : Bool) (exponent : Nat) :
    (DynamicFileQuantum.certify (source negative cancel) (target negative cancel)
      (environment exponent) rfl 27 3 3 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete (source negative cancel) (target negative cancel)
    (environment exponent) rfl 27 3 3 place inventory 256 8 256
    (code := code) (body := (source negative cancel).progBody.getD .nop)
    (tree := tree negative cancel exponent) (mapping := mapping)
  · cases negative <;> cases cancel <;> cbv
  · cases negative <;> cases cancel <;> rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · cases negative <;> cases cancel <;> rfl
  · exact target_expanded negative cancel exponent
  · exact plan negative cancel exponent
  · cases negative <;> cases cancel <;> cbv
  · decide +kernel
  · change (GuardedTargetExecution.atoms (tree negative cancel 0)).all
      (DynamicFileStructure.checkAction code 27 place inventory) = true
    cases negative <;> cases cancel <;> decide +kernel
  · exact (show (source negative cancel).progQubits = some (.lit 3) by
      cases negative <;> cases cancel <;> rfl)
  · change 0 + 3 ≤ 3
    decide +kernel
  · decide +kernel
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · cases negative <;> cases cancel <;> cbv
  · change ∀ i, CursorLogicalLayout.resolve code 3 inventory
      (DynamicFileStructure.initialCursor (environment 0)).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

def certificate (negative cancel : Bool) (exponent : Nat) :=
  (DynamicFileQuantum.certify (source negative cancel) (target negative cancel)
    (environment exponent) rfl 27 3 3 place inventory 256 8 256).toOption.get
      (by
        have h := generated negative cancel exponent
        cases he : DynamicFileQuantum.certify (source negative cancel) (target negative cancel)
            (environment exponent) rfl 27 3 3 place inventory 256 8 256 <;>
          simp [he, Except.isOk, Except.toBool, Except.toOption] at *)

#verify_clean generated
#verify_clean certificate

end FormalRV.CompilerExportTests.RotationCertificate
