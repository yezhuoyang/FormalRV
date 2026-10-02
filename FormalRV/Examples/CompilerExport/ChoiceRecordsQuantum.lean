import FormalRV.Examples.CompilerExport.ChoiceRecords

/-! Actual-file quantum controls for the guarded choice regression. These finite producer
checks supplement ChoiceRecords.constructed's uniform context theorem; they are not the missing
general retained-loop syntax construction. -/
namespace FormalRV.CompilerExportTests.ChoiceRecordsQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open ChoiceRecordsFixture ChoiceRecords
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦ if address.1 = "LogicData" then 0 else 1 + address.2
def inventory : List GroundFactor :=
  ("LogicData", 0, 0, .z) :: (List.range 6).map (fun i ↦ ("LogicalAncilla", i, 0, .z))

def actual (n : Fin 3) := FileQuantum.certify source target (environment n) rfl
  7 1 5 place inventory 32 8 32

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel

def certificate (n : Fin 3) := (actual n).toOption.get (actual_accepted n)

theorem correct (n : Fin 3) (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 7) :=
      ⟨DynamicFileStructure.initialCursor (environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 5) source.gadgets fuel
        (context n) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 1) (sourceWidth := 5)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

def corrupt (missingPlus : Bool) : FormalRV.QParamQEC.Syntax.Prog →
    FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.prepPlus band) => if missingPlus then .skip else .stmt (.prepPlus band)
  | .stmt (.magic .tState amount band) =>
      if missingPlus then .stmt (.magic .tState amount band)
      else .stmt (.magic .cczState amount band)
  | .seq first second => .seq (corrupt missingPlus first) (corrupt missingPlus second)
  | .forRange name lo hi body => .forRange name lo hi (corrupt missingPlus body)
  | .guard selector body => .guard selector (corrupt missingPlus body)
  | other => other

def mutated (missingPlus : Bool) (n : Fin 3) :=
  FileQuantum.certify source { target with body := corrupt missingPlus target.body }
    (environment n) rfl 7 1 5 place inventory 32 8 32

theorem mutations_rejected : ∀ missingPlus n,
    (mutated missingPlus n).toOption.isSome = false := by decide +kernel

#verify_clean actual_accepted
#verify_clean correct
#verify_clean mutations_rejected

end FormalRV.CompilerExportTests.ChoiceRecordsQuantum
