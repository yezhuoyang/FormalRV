import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.Source.SourceComposition
import FormalRV.Compile.Target.TargetComposition

/-!
# Uniform producer coverage from local syntax derivations

This module proves `complete`: uniform common-producer coverage from local syntax derivations. Source plans
and target expansion equations are constructed recursively, including arbitrary loop counts, placements,
nested calls and guarded allocation joins. Code, scope and local physical checks remain explicit
hypotheses.
-/

namespace FormalRV.Compile.ParametricFileCoverage

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open AddressedPauliMatrix TranslationValidation

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat)
    (hh : (ValidationTraversal.validateHeader source target environment).isOk = true)
    (hc : target.codes = [code]) (hcode : CodeInterpretation.checkCode code = true)
    (hsign : CodeRankCertificate.SignedConsistent code)
    (hrank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n)
    (hs : source.progBody = some body)
    (targetDerivation : TargetComposition.Derivation target.gadgets syntaxBudget callFuel
      (CheckedExecution.targetContext environment) target.body.spine tree)
    (sourceDerivation : SourceComposition.Derivation code target.mergedDecls source.gadgets
      callFuel (CheckedExecution.sourceContext environment) body
      [DynamicFileStructure.initialCursor environment] (DynamicPreparationMatch.spine tree) after)
    (hscope : DynamicFileScope.check source target environment
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        body) tree = true)
    (hl : layoutValid width code.n place inventory = true)
    (ha : (GuardedTargetExecution.atoms tree).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hcap : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (hq : CanonicalPreparation.check dataCapacity sourceWidth
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        body) = true)
    (mapping : Fin sourceWidth → Option (Fin (code.k * (addresses inventory).length)))
    (resolved : ∀ i, CursorLogicalLayout.resolve code dataCapacity inventory
      (DynamicFileStructure.initialCursor environment).ports i.val = .ok (mapping i))
    (injective : PartialLogicalLayout.Injective mapping) :
    (DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk = true := by
  exact DynamicFileCoverage.complete source target environment empty width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget hh hc hcode hsign hrank hs
    targetDerivation.expands sourceDerivation.plan hscope hl ha hd hb hcap hf hq
    mapping resolved injective

#verify_clean complete

end FormalRV.Compile.ParametricFileCoverage
