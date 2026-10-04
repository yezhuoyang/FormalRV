import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Compile.Register.FlatAncillaLayout
import FormalRV.Compile.Lowering.Loops.SparsePreparationLoop
import FormalRV.Examples.CompilerExport.LoopGapFixture

/-! Actual OCaml loop pitch gaps, including the empty loop and its continuation. The finite
whole-file regressions are separate from the uniform preparation-loop construction theorem. -/
namespace FormalRV.CompilerExportTests.LoopGap

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix LoopGapFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def code := target.codes[0]
def environment (n : Nat) : Environment := { vars := [("n", n)] }
def width (n : Nat) := n * 2 + 1
def inventory (n : Nat) := FlatAncillaLayout.inventory "LogicalAncilla" (width n)
def place := FlatAncillaLayout.place
def actual (n : Fin 4) := FileQuantum.certify source target (environment n) rfl
  (width n) 0 2 place (inventory n) 32 8 32

theorem accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel
def certificate (n : Fin 4) := (actual n).toOption.get (accepted n)

theorem correct (n : Fin 4) (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density (width n)) :=
      ⟨DynamicFileStructure.initialCursor (environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) source.gadgets fuel
        (CheckedExecution.sourceContext (environment n)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 0) (sourceWidth := 2)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

theorem continuation_slot : ∀ n, ∀ c ∈ (certificate n).structural.replay.after,
    c.reserved = width n ∧ c.addressing.ancilla 1 = some ("LogicalAncilla", n.val * 2, 0) :=
  by decide +kernel

def wrongMagic : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.magic _ count band) => .stmt (.magic .cczState count band)
  | .seq first second => .seq (wrongMagic first) (wrongMagic second)
  | .forRange name lo hi inside => .forRange name lo hi (wrongMagic inside)
  | .guard selectors inside => .guard selectors (wrongMagic inside)
  | program => program

theorem wrong_delivery_refused : ∀ n : Fin 4,
    (FileQuantum.certify source { target with body := wrongMagic target.body }
      (environment n) rfl (width n) 0 2 place (inventory n) 32 8 32).isOk = false :=
  by decide +kernel

def species (i : Nat) : MagicSpecies := if i = 0 then .tState else .yState
def offset (i : Nat) : Nat := if i = 0 then 0 else 1

/-- This uses no per-iteration cursor-path or checker-success premise. -/
theorem uniform_preparation_loop (count : Nat) :
    (SparseReplay.certifyAll code target.mergedDecls
      [DynamicFileStructure.initialCursor (environment count)]
      (SparsePreparationLoop.source
        (fun _ ↦ CheckedExecution.sourceContext (environment count)) species (fun _ ↦ .lit 0) count)
      (SparsePreparationLoop.target "LogicalAncilla" 0 2 offset species count)).isSome = true := by
  apply SparsePreparationLoop.accepted
  · exact Nat.le_refl 0
  · change 0 < 1; decide
  · intro i
    by_cases hi : i = 0 <;> simp [offset, species, hi, PreparationExecution.arity]

#verify_clean accepted
#verify_clean correct
#verify_clean continuation_slot
#verify_clean wrong_delivery_refused
#verify_clean uniform_preparation_loop

end FormalRV.CompilerExportTests.LoopGap
