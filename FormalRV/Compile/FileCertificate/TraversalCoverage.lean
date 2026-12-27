import FormalRV.Compile.FileCertificate.ParametricFileCoverage
import FormalRV.Compile.Source.SourceTraversal
import FormalRV.Compile.Lowering.Resources.ReservationTraversal
import FormalRV.Compile.Register.InitialLogicalLayout
import FormalRV.Compile.Register.VirtualLayout

/-!
# Coverage with global source and resource checks discharged

This module proves coverage with the global source and resource checks discharged by syntax inductions
(`scope`, `complete`). Local source bounds and allocation windows remain explicit well-formedness obligations.
Physical action validity and the source/target compilation derivations are separate inputs.
-/

namespace FormalRV.Compile.TraversalCoverage

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation
open ReservationTraversal (Bases Windows Ordered)

theorem scope (source : SourceFile) (target : File) (env : Environment)
    (program : SourceExecution.Action) (tree : GuardedTargetExecution.Action)
    (header : ValidationTraversal.FileHeader)
    (hh : ValidationTraversal.validateHeader source target env = .ok header)
    (hc : target.progC = some classical) (hp : target.progAnc = some physical)
    (sourceBound : DynamicFileScope.sourceBounds header.sourceWidth program = true)
    (resources : ReservationTraversal.Derivation start tree finish)
    (prior : Windows {} start
      ⟨env.usedAncilla, env.usedRecord, env.usedSyndrome, []⟩)
    (capacity : Ordered finish
      ⟨env.eval physical, env.eval classical, env.eval classical, header.logicalAncillas⟩) :
    DynamicFileScope.check source target env program tree = true := by
  obtain ⟨ha, hr, hs, hl⟩ := ReservationTraversal.checked resources _ prior capacity
  simp only [DynamicFileScope.check, hh, hc, hp, sourceBound, ha, hr, hs]
  simpa using! hl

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
    (ha : (GuardedTargetExecution.atoms tree).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hcap : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < code.k)
    (present : ∀ i < dataCapacity,
      (environment.dataFamily, i / code.k) ∈ AddressedPauliMatrix.addresses inventory) :
    (DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk = true := by
  have bounds := sourceRequirements.bounds
  let initial := InitialLogicalLayout.certificate code dataCapacity sourceWidth inventory
    (DynamicFileStructure.initialCursor environment).ports empty positive present
  exact ParametricFileCoverage.complete source target environment empty width dataCapacity
    sourceWidth place inventory loopBudget callFuel syntaxBudget (by rw [hh]; rfl) hc hcode
    hsign hrank hs targetDerivation sourceDerivation
    (scope source target environment _ tree header hh classicalHeader physicalHeader bounds.1
      resources prior capacity) physicalLayout.checked ha hd hb hcap hf bounds.2
    initial.mapping initial.resolved initial.layout.injective

#verify_clean scope
#verify_clean complete

end FormalRV.Compile.TraversalCoverage
