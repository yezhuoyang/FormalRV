import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.Code.CodeRankCertificate

/-!
# Quantum translation certificates with mandatory code rank and dependency signs

Every accepted file carries both an actual execution certificate and a certificate for its
declared code. Rank and signs are checked even when the source body is empty. The witness
producer is untrusted: every supplied basis, dual, coefficient and sign equation is checked.
-/

namespace FormalRV.Compile.RankedExecution

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open TranslationValidation
open ExecutionSimulation (observe Valid)
open AddressedPauliMatrix (Placement Density)

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  execution : CheckedExecution.Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget
  rank : CodeRankCertificate.Certificate execution.code

abbrev WitnessProducer := (code : CodeBlock) → Option (CodeRankCertificate.Witness code)

/-- Supply a witness for exactly one declaration; mismatched declarations are refused. -/
def onlyWitness (code : CodeBlock) (w : CodeRankCertificate.Witness code) : WitnessProducer :=
  fun candidate ↦ if h : candidate = code then some (h.symm ▸ w) else none

def certify (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor) (producer : WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := do
  let execution ← CheckedExecution.certify source target environment width place inventory
    loopBudget callFuel syntaxBudget
  let some w := producer execution.code | throw "ranked certificate: no witness for declared code"
  let some rank := CodeRankCertificate.certify execution.code w
    | throw "ranked certificate: invalid code rank or dependency signs"
  return ⟨execution, rank⟩

def check (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor) (producer : WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify source target environment width place inventory producer
      loopBudget callFuel syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor) (producer : WitnessProducer)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check source target environment width place inventory producer
      loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hc : certify source target environment width place inventory producer
      loopBudget callFuel syntaxBudget with
  | ok c => exact ⟨c⟩
  | error message => simp [hc] at h

/-- Actual branch/record simulation together with actual code rank and consistent dependency signs.
The initial codespace hypothesis is unchanged; nonzero encoding is a separate certificate. -/
theorem Certificate.correct
    {source : SourceFile} {target : File} {environment : Environment}
    {width : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate source target environment width place inventory loopBudget callFuel
    syntaxBudget) (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    (state : TargetExecution.State (Density width))
    (hstate : AddressedExecution.GlobalSpace c.execution.code width place inventory state.quantum) :
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.execution.code) +
        c.execution.code.k = c.execution.code.n ∧
      CodeRankCertificate.SignedConsistent c.execution.code ∧
      ∃ after outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.execution.code
          delivery)
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body state = .ok outputs ∧
        Instrument.eval
            (ExecutionLaws.sourceLeaf (AddressedExecution.model width place) c.execution.code
              (CheckedExecution.addressing environment))
            source.gadgets callFuel (CheckedExecution.sourceContext environment) c.execution.body
            (observe {} initial state) = .ok (outputs.map (observe after initial)) ∧
        Valid (AddressedExecution.GlobalSpace c.execution.code width place inventory) outputs :=
  ⟨c.rank.rank_correct, c.rank.signed_consistent, c.execution.correct initial delivery state hstate⟩

#verify_clean check_sound
#verify_clean Certificate.correct

end FormalRV.Compile.RankedExecution
