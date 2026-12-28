import FormalRV.Compile.FileCertificate.ConstructedTraversal
import FormalRV.Compile.FileCertificate.PhysicalFileCoverage

/-!
# Constructed receipts and whole-file quantum coverage

This module connects automatically constructed source/emission receipts to whole-file quantum
coverage (`complete`, `complete_allocated`). The derivations, intermediate cursors and loop
summaries are obtained from one executable construction. Its acceptance still needs to be proved for
arbitrary successful OCaml lowering; the local code, source, allocation and layout conditions retain
their existing meaning.
-/

namespace FormalRV.Compile.ConstructedQuantumCoverage

open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation
open ReservationTraversal (Bases Windows Ordered)

theorem complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat)
    (result : ConstructedTraversal.Certificate source target environment callFuel syntaxBudget)
    (header : ValidationTraversal.FileHeader)
    (hh : ValidationTraversal.validateHeader source target environment = .ok header)
    (hcode : CodeInterpretation.checkCode result.code = true)
    (hsign : CodeRankCertificate.SignedConsistent result.code)
    (hrank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan result.code) +
      result.code.k = result.code.n)
    (sourceRequirements : SourceTraversal.All
      (SourceTraversal.LeafBounds header.sourceWidth dataCapacity sourceWidth)
      source.gadgets callFuel (CheckedExecution.sourceContext environment) result.program)
    (resources : ReservationTraversal.Derivation start result.emitted.tree finish)
    (prior : Windows {} start
      ⟨environment.usedAncilla, environment.usedRecord, environment.usedSyndrome, []⟩)
    (classicalHeader : target.progC = some classical)
    (physicalHeader : target.progAnc = some physical)
    (capacity : Ordered finish ⟨environment.eval physical, environment.eval classical,
      environment.eval classical, header.logicalAncillas⟩)
    (physicalLayout : VirtualLayout.Valid width result.code.n place inventory)
    (actions : PhysicalActionRequirements.All result.code inventory result.emitted.tree)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hcap : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < result.code.k)
    (present : ∀ i < dataCapacity,
      (environment.dataFamily, i / result.code.k) ∈ AddressedPauliMatrix.addresses inventory) :
    (DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk = true := by
  exact PhysicalFileCoverage.complete source target environment empty width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget header hh result.codeDeclared hcode hsign hrank
    result.sourceBody result.emitted.derivation result.sourceReceipt.derivation sourceRequirements
    resources prior classicalHeader physicalHeader capacity physicalLayout actions
    hd hb hcap hf positive present

/-- The production-facing wrapper obtains allocation derivations from emitted operations;
only the initial allocation contract and declared final capacities remain caller obligations. -/
theorem complete_allocated (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : AddressedPauliMatrix.Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat)
    (result : ConstructedTraversal.Allocated source target environment callFuel syntaxBudget start)
    (header : ValidationTraversal.FileHeader)
    (hh : ValidationTraversal.validateHeader source target environment = .ok header)
    (hcode : CodeInterpretation.checkCode result.traversal.code = true)
    (hsign : CodeRankCertificate.SignedConsistent result.traversal.code)
    (hrank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan result.traversal.code) +
      result.traversal.code.k = result.traversal.code.n)
    (sourceRequirements : SourceTraversal.All
      (SourceTraversal.LeafBounds header.sourceWidth dataCapacity sourceWidth)
      source.gadgets callFuel (CheckedExecution.sourceContext environment) result.traversal.program)
    (prior : Windows {} start
      ⟨environment.usedAncilla, environment.usedRecord, environment.usedSyndrome, []⟩)
    (classicalHeader : target.progC = some classical)
    (physicalHeader : target.progAnc = some physical)
    (capacity : Ordered result.resources.after
      ⟨environment.eval physical, environment.eval classical,
        environment.eval classical, header.logicalAncillas⟩)
    (physicalLayout : VirtualLayout.Valid width result.traversal.code.n place inventory)
    (actions : PhysicalActionRequirements.All result.traversal.code inventory
      result.traversal.emitted.tree)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hcap : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < result.traversal.code.k)
    (present : ∀ i < dataCapacity,
      (environment.dataFamily, i / result.traversal.code.k) ∈
        AddressedPauliMatrix.addresses inventory) :
    (DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk = true := by
  exact complete source target environment empty width dataCapacity sourceWidth place inventory
    loopBudget callFuel syntaxBudget result.traversal header hh hcode hsign hrank
    sourceRequirements result.resources.derivation prior classicalHeader physicalHeader capacity
    physicalLayout actions hd hb hcap hf positive present

#verify_clean complete_allocated
#verify_clean complete

end FormalRV.Compile.ConstructedQuantumCoverage
