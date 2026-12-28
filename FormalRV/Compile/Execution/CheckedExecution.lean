import FormalRV.Compile.Execution.ExecutionLaws

/-!
# Proof-producing entry point for quantum translation validation

This module is a proof-producing file entry point for quantum translation validation (`check`,
`certify`, `Certificate`). It combines the whole-file signature/resource check, independent
source/target execution expansion, exact action coverage, record correspondence and the concrete
addressed signed-support certificate; `check_sound` and `Certificate.correct` state its conclusion.
The source and target ASTs remain unchanged. Preparation and symbolic synthesis are outside this
quantum fragment; a failed check never becomes a compiler-correctness theorem.
-/

namespace FormalRV.Compile.CheckedExecution

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.ExecutionMatch (Addressing)
open FormalRV.Compile.ExecutionSimulation (Records observe Valid)
open FormalRV.Compile.AddressedPauliMatrix (Placement Density)

def sourceContext (environment : Environment) : Instrument.Context :=
  { env := environment.vars
    aenv := environment.arrays
    place := fun i ↦ some (environment.dataOffset + i) }

def targetContext (environment : Environment) : TargetExecution.Context :=
  { environment := environment }

def addressing (environment : Environment) : Addressing :=
  { dataFamily := environment.dataFamily, ancilla := environment.ancilla }

/-- Every field is a checked condition about the original file objects or their independent
execution views. No quantum equality or intermediate codespace hypothesis is a field. -/
structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  code : CodeBlock
  codeDeclared : target.codes = [code]
  body : QParamPPMAST
  sourceBody : source.progBody = some body
  shape : ValidationTraversal.checkFile source target environment loopBudget callFuel = true
  instructions : List TargetExecution.Action
  expanded : TargetExecution.expand target.gadgets syntaxBudget callFuel
    (targetContext environment) target.body.spine = .ok instructions
  matched : ExecutionMatch.check code target.mergedDecls (addressing environment) {}
    (SourceExecution.expand source.gadgets callFuel (sourceContext environment) body)
    instructions = true
  operators : instructions.all
    (AddressedExecution.checkExecutionAction code width place inventory) = true

/-- Construct a proof-carrying certificate or return an explicit refusal. -/
def certify (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := do
  if hshape : ValidationTraversal.checkFile source target environment loopBudget callFuel =
    true then
    match hc : target.codes with
    | [code] =>
      match hs : source.progBody with
      | none => throw "quantum certificate: source has no program body"
      | some body =>
        match he : TargetExecution.expand target.gadgets syntaxBudget callFuel
            (targetContext environment) target.body.spine with
        | .error message => throw message
        | .ok instructions =>
          if hm : ExecutionMatch.check code target.mergedDecls (addressing environment) {}
              (SourceExecution.expand source.gadgets callFuel (sourceContext environment) body)
              instructions = true then
            if ho : instructions.all
                (AddressedExecution.checkExecutionAction code width place inventory) = true then
              return ⟨code, hc, body, hs, hshape, instructions, he, hm, ho⟩
            else throw "quantum certificate: invalid code supports, placement, or global check inventory"
          else throw "quantum certificate: execution mismatch or unsupported preparation/synthesis"
    | _ => throw "quantum certificate: expected one declared base code"
  else throw "quantum certificate: whole-file signature, scope, protocol, or resource check failed"

def check (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify source target environment width place inventory loopBudget callFuel
    syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check source target environment width place inventory loopBudget callFuel syntaxBudget =
    true) : Nonempty (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hresult : certify source target environment width place inventory
      loopBudget callFuel syntaxBudget with
  | ok certificate => exact ⟨certificate⟩
  | error message => simp [hresult] at h

/-- Accepted actual source/target files agree on all public outcome branches and records, and
every resulting branch remains in the global parent codespaces. The theorem quantifies over
arbitrary parameters and placements; it does not infer acceptance for unchecked parameters. -/
theorem Certificate.correct
    {source : SourceFile} {target : File} {environment : Environment}
    {width : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (certificate : Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    (state : TargetExecution.State (Density width))
    (hstate : AddressedExecution.GlobalSpace certificate.code width place inventory state.quantum) :
    ∃ after outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) certificate.code
        delivery)
        target.gadgets syntaxBudget callFuel (targetContext environment) target.body state =
          .ok outputs ∧
      Instrument.eval
          (ExecutionLaws.sourceLeaf (AddressedExecution.model width place) certificate.code
            (addressing environment))
          source.gadgets callFuel (sourceContext environment) certificate.body
          (observe {} initial state) = .ok (outputs.map (observe after initial)) ∧
      Valid (AddressedExecution.GlobalSpace certificate.code width place inventory) outputs :=
  ExecutionLaws.checked_execution_correct certificate.code target.mergedDecls
    (addressing environment)
    width place inventory initial delivery source.gadgets target.gadgets (sourceContext environment)
    (targetContext environment) certificate.body target.body callFuel callFuel syntaxBudget
    certificate.instructions certificate.expanded {} certificate.matched certificate.operators
    state hstate

#verify_clean check_sound
#verify_clean Certificate.correct

end FormalRV.Compile.CheckedExecution
