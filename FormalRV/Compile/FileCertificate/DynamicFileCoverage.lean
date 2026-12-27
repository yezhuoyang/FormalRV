import FormalRV.Compile.FileCertificate.DynamicFileQuantum

/-!
# Declaration-to-file coverage of the dynamic quantum producer

This module proves `complete`: declaration-to-file coverage of the common dynamic quantum producer. The
hypotheses are independent structural matching, signed rank validity, and finite bounds/address checks; no
encoder, accepted structural certificate or quantum compatibility equation is supplied.
-/

namespace FormalRV.Compile.DynamicFileCoverage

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
    (he : GuardedTargetExecution.expand target.gadgets syntaxBudget callFuel
      (CheckedExecution.targetContext environment) target.body.spine = .ok tree)
    (plan : DynamicReplay.Plan code target.mergedDecls
      [DynamicFileStructure.initialCursor environment]
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        body) (DynamicPreparationMatch.spine tree) after)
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
  have complete := DynamicFileStructure.certify_complete source target environment width place
    inventory loopBudget callFuel syntaxBudget hh hc hcode hsign hrank hs he plan hscope hl ha
  cases hg : DynamicFileStructure.certify source target environment width place inventory
      loopBudget callFuel syntaxBudget with
  | error message => simp [hg, Except.isOk, Except.toBool] at complete
  | ok structural =>
    have sameCode : structural.code = code := by
      simpa only [List.cons.injEq, and_true] using! structural.codeDeclared.symm.trans hc
    have sameBody : structural.body = body :=
      Option.some.inj (structural.sourceBody.symm.trans hs)
    apply DynamicFileQuantum.certify_complete source target environment empty width dataCapacity
      sourceWidth place inventory loopBudget callFuel syntaxBudget structural hg hd hb hcap hf
    · simpa only [sameBody] using! hq
    · rw [sameCode]
      exact CursorObservationFamily.generate_complete ⟨mapping, resolved, ⟨injective⟩⟩

#verify_clean complete

end FormalRV.Compile.DynamicFileCoverage
