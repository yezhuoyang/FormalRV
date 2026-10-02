import FormalRV.Examples.CompilerExport.MixedLoopRecordsCore
import FormalRV.Examples.CompilerExport.AffineLoopRecords

/-! Actual scalar writes surrounding a retained strided producer/consumer loop. The producer
summary is computed from its exported source body, including all four resource envelopes. -/
namespace FormalRV.CompilerExportTests.MixedLoopRecords

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix MixedLoopRecordsFixture
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def inventory : List GroundFactor := [("LogicData", 0, 0, .z)]
def place : Placement := fun _ _ ↦ 0

def actual (n : Fin 4) := FileQuantum.certify source target (environment n) rfl
  1 1 1 place inventory 96 8 96

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel

def certificate (n : Fin 4) := (actual n).toOption.get (actual_accepted n)

theorem actual_correct (n : Fin 4) (budget fuel : Nat) (hb : 96 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 1) :=
      ⟨DynamicFileStructure.initialCursor (environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 1) source.gadgets fuel
        (CheckedExecution.sourceContext (environment n)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 1) (sourceWidth := 1)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

def emittedSelector (site : Nat) : FormalRV.QParamQEC.Syntax.Band :=
  (AffineLoopRecords.selectors target.body)[site]?.getD ⟨.lit 0, .lit 0⟩

theorem emitted_pairs (n j : Nat) :
    (emittedSelector 0).at { environment n with vars := [("j", j + 1), ("n", n)] } =
        (4 + j * 2, 4 + j * 2 + 2) ∧
    (emittedSelector 1).at (environment n) = (0, 2) ∧
    (emittedSelector 2).at (environment n) = (finalC.band.at (environment n)) := by
  change (4 + (j + 1 - 1) * 2, 4 + (j + 1 - 1) * 2 + 2) = _ ∧ _ = _ ∧ _ = _
  simp
  exact ⟨rfl, rfl⟩

def staleFinal : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.condFrame [.bits .cRec band depth] factors) =>
      .stmt (.condFrame [.bits .cRec (if band == finalC.band then oldC.band else band) depth]
        factors)
  | .seq first second => .seq (staleFinal first) (staleFinal second)
  | .forRange name lo hi body => .forRange name lo hi (staleFinal body)
  | .guard conditions body => .guard conditions (staleFinal body)
  | body => body

def wrong (n : Fin 4) := FileQuantum.certify source { target with body := staleFinal target.body }
  (environment n) rfl 1 1 1 place inventory 96 8 96

theorem stale_scalar_rejected : ∀ n, (wrong n).toOption.isSome = false := by decide +kernel

#verify_clean emitted_pairs
#verify_clean stale_scalar_rejected
#verify_clean actual_accepted
#verify_clean actual_correct

end FormalRV.CompilerExportTests.MixedLoopRecords
