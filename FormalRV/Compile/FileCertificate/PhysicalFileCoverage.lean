import FormalRV.Compile.FileCertificate.TraversalCoverage
import FormalRV.Compile.FileCertificate.PhysicalActionRequirements

/-!
# Whole-file coverage with derived physical action checks

This module proves `complete`: whole-file coverage with physical action checks derived from local
logical operands. Source/target compilation derivations and their local scope and reservation
hypotheses remain explicit; successful physical, canonical or whole-file Boolean checks are not
inputs.
-/

namespace FormalRV.Compile.PhysicalFileCoverage

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation
open ReservationTraversal (Bases Windows Ordered)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) (header : ValidationTraversal.FileHeader)
    (hh : ValidationTraversal.validateHeader source target environment = .ok header)
    (hc : target.codes = [code]) (hcode : CodeInterpretation.checkCode code = true)
    (hsign : CodeRankCertificate.SignedConsistent code)
    (hrank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n)
    (hs : source.progBody = some body)
    (targetDerivation : TargetComposition.Derivation target.gadgets syntaxBudget callFuel
      (CheckedExecution.targetContext environment) target.body.spine tree)
    (sourceDerivation : SourceComposition.Derivation code target.mergedDecls source.gadgets
      callFuel (CheckedExecution.sourceContext environment) body
      [DynamicFileStructure.initialCursor environment] (DynamicPreparationMatch.spine tree) after)
    (sourceRequirements : SourceTraversal.All
      (SourceTraversal.LeafBounds header.sourceWidth dataCapacity sourceWidth)
      source.gadgets callFuel (CheckedExecution.sourceContext environment) body)
    (resources : ReservationTraversal.Derivation start tree finish)
    (prior : Windows {} start
      ⟨environment.usedAncilla, environment.usedRecord, environment.usedSyndrome, []⟩)
    (classicalHeader : target.progC = some classical)
    (physicalHeader : target.progAnc = some physical)
    (capacity : Ordered finish ⟨environment.eval physical, environment.eval classical,
      environment.eval classical, header.logicalAncillas⟩)
    (physicalLayout : VirtualLayout.Valid width code.n place inventory)
    (actions : PhysicalActionRequirements.All code inventory tree)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hcap : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < code.k)
    (present : ∀ i < dataCapacity,
      (environment.dataFamily, i / code.k) ∈ AddressedPauliMatrix.addresses inventory) :
    (DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk = true := by
  exact TraversalCoverage.complete source target environment empty width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget header hh hc hcode hsign hrank hs
    targetDerivation sourceDerivation sourceRequirements resources prior classicalHeader
    physicalHeader capacity physicalLayout
    (PhysicalActionRequirements.all_checked code hcode physicalLayout tree actions)
    hd hb hcap hf positive present

#verify_clean complete

end FormalRV.Compile.PhysicalFileCoverage
