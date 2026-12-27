import FormalRV.Compile.Execution.Dynamic.DynamicReplaySimulation
import FormalRV.Compile.Register.Signed.SignedDelivery
import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Execution.Dynamic.DynamicFileScope

/-!
# File-level structural production for dynamic execution

This module produces file-level structural evidence for dynamic execution (`certify`, `Certificate`,
`certify_complete`). This stage generates code and replay evidence and validates physical resource bounds
(`Certificate.rank`, `Certificate.delivery_checked`, `Certificate.executed`). Quantum layout and observation
evidence is a separate stage; structural acceptance is not advertised as complete certification.
-/

namespace FormalRV.Compile.DynamicFileStructure

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File CodeBlock)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement)

def initialCursor (environment : Environment) : GuardedPreparationCursor.Cursor :=
  { addressing := CheckedExecution.addressing environment }

def checkAction (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) : TargetExecution.Action → Bool
  | .preparation species family band =>
      PreparationDeliveryLayout.check code width place inventory species family band
  | action => AddressedExecution.checkExecutionAction code width place inventory action

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  code : CodeBlock
  codeDeclared : target.codes = [code]
  block : CertifiedCodeBlock.Certificate code
  physicalLayout : AddressedPauliMatrix.layoutValid width code.n place inventory = true
  body : QParamPPMAST
  sourceBody : source.progBody = some body
  tree : GuardedTargetExecution.Action
  expanded : GuardedTargetExecution.expand target.gadgets syntaxBudget callFuel
    (CheckedExecution.targetContext environment) target.body.spine = .ok tree
  scope : DynamicFileScope.check source target environment
    (SourceExecution.expand source.gadgets callFuel
      (CheckedExecution.sourceContext environment) body)
    tree = true
  replay : DynamicReplayProducer.Certificate code target.mergedDecls [initialCursor environment]
    (SourceExecution.expand source.gadgets callFuel
      (CheckedExecution.sourceContext environment) body)
    tree
  actions : (GuardedTargetExecution.atoms tree).all (checkAction code width place inventory) = true

def certify (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) :
    Except String (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := do
  if (ValidationTraversal.validateHeader source target environment).isOk then
    match hc : target.codes with
    | [code] =>
      let block ← LogicalEncoderSearch.generate code
      match hs : source.progBody with
      | none => throw "dynamic structure: absent source body"
      | some body =>
        match he : GuardedTargetExecution.expand target.gadgets syntaxBudget callFuel
            (CheckedExecution.targetContext environment) target.body.spine with
        | .error message => throw message
        | .ok tree =>
          let some replay := DynamicReplayProducer.certifyAll code target.mergedDecls
              [initialCursor environment]
              (SourceExecution.expand source.gadgets callFuel
                (CheckedExecution.sourceContext environment) body) tree
            | throw "dynamic structure: branch port, record or action mismatch"
          if ha : (GuardedTargetExecution.atoms tree).all
              (checkAction code width place inventory) = true then
            if hscope : DynamicFileScope.check source target environment
                (SourceExecution.expand source.gadgets callFuel
                  (CheckedExecution.sourceContext environment) body) tree = true then
              if hl : AddressedPauliMatrix.layoutValid width code.n place inventory = true then
                return ⟨code, hc, block, hl, body, hs, tree, he, hscope, replay, ha⟩
              else throw "dynamic structure: aliased or out-of-bounds virtual block inventory"
            else throw "dynamic structure: source bounds or reserved resource bands failed"
          else throw "dynamic structure: invalid observable, resource band or physical placement"
    | _ => throw "dynamic structure: expected one declared code"
  else throw "dynamic structure: whole-file header check failed"

theorem Certificate.rank (c : Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget) :
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.code) + c.code.k = c.code.n ∧
      CodeRankCertificate.SignedConsistent c.code :=
  ⟨c.block.rank.rank_correct, c.block.rank.signed_consistent⟩

theorem Certificate.delivery_checked
    (c : Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (species : MagicSpecies) (family : String)
    (band : TargetExecution.Pair)
    (h : .preparation species family band ∈ GuardedTargetExecution.atoms c.tree) :
    PreparationDeliveryLayout.check c.code width place inventory species family band = true :=
  List.all_eq_true.mp c.actions _ h

/-- The replay's physical execution is the original target program's independently expanded view. -/
theorem Certificate.executed (c : Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget) (leaf : TargetExecution.Action → TargetExecution.Step P)
    (state : GuardedObservation.State P) :
    GuardedTargetExecution.denote leaf target.gadgets syntaxBudget callFuel
      (CheckedExecution.targetContext environment) target.body state.physical =
        .ok ((c.replay.plan.run leaf state).map GuardedObservation.State.physical) := by
  rw [GuardedTargetExecution.denote, c.expanded]
  exact congrArg Except.ok (c.replay.erases leaf state).symm

variable {code : CodeBlock}

/-- Structural coverage combines M1's declaration coverage and independent replay matching.
The remaining premises are the actual finite file, resource and address checks. -/
theorem certify_complete (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat)
    (hh : (ValidationTraversal.validateHeader source target environment).isOk = true)
    (hc : target.codes = [code]) (hcode : CodeInterpretation.checkCode code = true)
    (hsign : CodeRankCertificate.SignedConsistent code)
    (hrank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n)
    (hs : source.progBody = some body)
    (he : GuardedTargetExecution.expand target.gadgets syntaxBudget callFuel
      (CheckedExecution.targetContext environment) target.body.spine = .ok tree)
    (plan : DynamicReplay.Plan code target.mergedDecls [initialCursor environment]
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        body) (DynamicPreparationMatch.spine tree) after)
    (hscope : DynamicFileScope.check source target environment
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        body) tree = true)
    (hl : AddressedPauliMatrix.layoutValid width code.n place inventory = true)
    (ha : (GuardedTargetExecution.atoms tree).all (checkAction code width place inventory) = true) :
    (certify source target environment width place inventory
      loopBudget callFuel syntaxBudget).isOk = true := by
  have hblock := LogicalEncoderComplete.generate_complete code hcode hsign hrank
  have hplan := DynamicReplayProducer.certifyAll_complete plan (by simp)
  cases hb : LogicalEncoderSearch.generate code with
  | error message =>
    rw [hb] at hblock
    exact False.elim (Bool.false_ne_true hblock)
  | ok block =>
    cases hp : DynamicReplayProducer.certifyAll code target.mergedDecls [initialCursor environment]
        (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
          body) tree with
    | none => simp [hp] at hplan
    | some replay =>
      simp only [certify, hh, ite_true]
      split
      · rename_i actual hac
        have heq : actual = code := by simpa using! hac.symm.trans hc
        subst actual
        simp only [hb, Bind.bind, Except.bind]
        split
        · rename_i hn
          simp [hs] at hn
        · rename_i actualBody hab
          have hbody : actualBody = body := Option.some.inj (hab.symm.trans hs)
          subst actualBody
          split
          · rename_i message hem
            simp [he] at hem
          · rename_i actualTree het
            have htree : actualTree = tree := Except.ok.inj (het.symm.trans he)
            subst actualTree
            simp [hp, hscope, hl, ha]
            rfl
      · simp_all

#verify_clean certify
#verify_clean Certificate.rank
#verify_clean Certificate.delivery_checked
#verify_clean Certificate.executed
#verify_clean certify_complete

end FormalRV.Compile.DynamicFileStructure
