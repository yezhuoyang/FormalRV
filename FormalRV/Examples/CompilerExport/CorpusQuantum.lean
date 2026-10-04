import FormalRV.Examples.CompilerExport.CorpusParametricSurgery
import FormalRV.Examples.CompilerExport.CorpusParametricSurface
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Complete quantum receipts for the actual loop and gadget Examples at n=2, base=1.
The parameter point exercises two iterations, a nonzero offset, and five declared input wires.
These are concrete whole-file proofs; the accompanying bounds and local surgery proofs
quantify over all parameters. -/
namespace FormalRV.CompilerExportTests.CorpusQuantum

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def source (gadget : Bool) : FormalRV.QParamQEC.Syntax.SourceFile :=
  if gadget then CorpusGadgetLoop.source else CorpusLoopMerge.source

def target (gadget : Bool) : FormalRV.QParamQEC.Syntax.File :=
  if gadget then CorpusGadgetLoop.target else CorpusLoopMerge.target

abbrev code := CorpusParametricSurgery.code

def environment : Environment := CorpusParametricBounds.environment 2 1

def place : Placement := fun address slot ↦ address.2 * 9 + slot

def inventory : List GroundFactor :=
  (List.range 5).map (fun i ↦ ("LogicData", i, 0, .z))

def expansion (gadget : Bool) := GuardedTargetExecution.expand
  (target gadget).gadgets 256 8 (CheckedExecution.targetContext environment)
  (target gadget).body.spine

theorem expanded (gadget : Bool) : (expansion gadget).toOption.isSome = true := by
  cases gadget <;> decide +kernel

def tree (gadget : Bool) := (expansion gadget).toOption.get (expanded gadget)

def expandedSource (gadget : Bool) := SourceExecution.expand (source gadget).gadgets 8
  (CheckedExecution.sourceContext environment) ((source gadget).progBody.getD .nop)

theorem matched (gadget : Bool) :
    (DynamicReplayProducer.certifyAll code (target gadget).mergedDecls
      [DynamicFileStructure.initialCursor environment]
      (expandedSource gadget) (tree gadget)).isSome =
        true := by
  cases gadget <;> decide +kernel

def replay (gadget : Bool) :=
  (DynamicReplayProducer.certifyAll code (target gadget).mergedDecls
    [DynamicFileStructure.initialCursor environment] (expandedSource gadget) (tree gadget)).get
      (matched gadget)

def mapping (i : Fin 5) :
    Option (Fin (code.k * (addresses inventory).length)) :=
  if i.val < 5 then InventoryLogicalLayout.coordinate code.k inventory
    ("LogicData", i.val, 0) else none

theorem generated (gadget : Bool) :
    (DynamicFileQuantum.certify (source gadget) (target gadget) environment rfl 45
      5 5 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete (source gadget) (target gadget) environment rfl 45
    5 5 place inventory 256 8 256
    (code := code) (body := (source gadget).progBody.getD .nop) (tree := tree gadget)
    (mapping := mapping)
  · cases gadget <;> decide +kernel
  · cases gadget <;> rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · cases gadget <;> rfl
  · have h := expanded gadget
    change expansion gadget = .ok (tree gadget)
    cases he : expansion gadget <;>
      simp [he, Except.toOption, tree] at *
  · exact (replay gadget).plan
  · cases gadget <;> decide +kernel
  · cases gadget <;> decide +kernel
  · cases gadget <;> decide +kernel
  · exact (show (source gadget).progQubits =
      some (.add (.var "base") (.mul (.lit 2) (.var "n"))) by cases gadget <;> rfl)
  · decide +kernel
  · cases gadget <;> decide +kernel
  · decide +kernel
  · cases gadget <;> decide +kernel
  · cases gadget <;> decide +kernel
  · cases gadget <;> decide +kernel

def certificate (gadget : Bool) :=
  (DynamicFileQuantum.certify (source gadget) (target gadget) environment rfl 45
    5 5 place inventory 256 8 256).toOption.get (by
      have h := generated gadget
      cases he : DynamicFileQuantum.certify (source gadget) (target gadget) environment rfl
          45 5 5 place inventory 256 8 256 <;>
        simp [he, Except.isOk, Except.toBool, Except.toOption] at *)

theorem declared_input (gadget : Bool) : (certificate gadget).inputWidth = 5 := by
  have hd : (certificate gadget).declared =
      .add (.var "base") (.mul (.lit 2) (.var "n")) :=
    Option.some.inj ((certificate gadget).declared_eq.symm.trans (by cases gadget <;> rfl))
  simp [DynamicFileQuantum.Certificate.inputWidth, hd, environment,
    CorpusParametricBounds.environment, nexpr_eval]

theorem correct (gadget : Bool) (budget fuel : Nat) (hb : 256 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate gadget).inputWidth) :
    let c := certificate gadget
    let start : GuardedObservation.State (Density 45) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) (target gadget).gadgets
      budget fuel (CheckedExecution.targetContext environment) (target gadget).body
      start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 5 5) (source gadget).gadgets fuel
      (CheckedExecution.sourceContext environment) ((source gadget).progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 5)
        (sourceWidth := 5) c.structural initial)) :=
  CertifiedFuel.correct (certificate gadget) budget fuel hb hf initial outcomes ρ

theorem artifact_associated (gadget : Bool) :
    ArtifactSurface.checkTarget
      (if gadget then CorpusGadgetLoop.qecText else CorpusLoopMerge.qecText)
      (target gadget) = true := by
  cases gadget
  · exact CorpusParametricSurface.surface_loop
  · exact CorpusParametricSurface.surface_gadget

#verify_clean declared_input
#verify_clean artifact_associated
#verify_clean correct
#verify_clean expanded
#verify_clean matched
#verify_clean generated
#verify_clean certificate

end FormalRV.CompilerExportTests.CorpusQuantum
