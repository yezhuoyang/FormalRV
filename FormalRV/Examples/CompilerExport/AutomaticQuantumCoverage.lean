import FormalRV.Compile.FileCertificate.ConstructedQuantumCoverage
import FormalRV.Examples.CompilerExport.GuardedLoopQuantum

/-! A real guarded preparation/surgery loop reaches the whole-file quantum checker through
automatically constructed source and emission derivations. The existing general local bounds,
code and placement lemmas discharge the remaining physical obligations. -/
namespace FormalRV.CompilerExportTests.AutomaticQuantumCoverage

open FormalRV.Compile
open TranslationValidation
open GuardComposition.Loop
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem constructed :
    (ConstructedTraversal.certify source target (environment 2) 8 128).isSome = true := by
  decide +kernel

def receipt := (ConstructedTraversal.certify source target (environment 2) 8 128).get constructed

theorem code_eq : receipt.code = GuardComposition.Loop.code := by
  have declared := receipt.codeDeclared
  change [GuardComposition.Loop.code] = [receipt.code] at declared
  exact (List.cons.inj declared).1.symm

theorem program_eq : receipt.program = source.progBody.getD .nop := by
  exact Option.some.inj (receipt.sourceBody.symm.trans (show source.progBody = some _ from rfl))

theorem tree_eq : receipt.emitted.tree = tree 2 :=
  Except.ok.inj (receipt.emitted.expands.symm.trans (target_expanded 2))

theorem allocations_constructed :
    (ReservationProducer.certify {} receipt.emitted.tree).isSome = true := by decide +kernel

def allocated : ConstructedTraversal.Allocated source target (environment 2) 8 128 {} :=
  ⟨receipt, (ReservationProducer.certify {} receipt.emitted.tree).get allocations_constructed⟩

/-- Neither source/target derivation nor a successful whole-file quantum check is an input. -/
theorem generated :
    (DynamicFileQuantum.certify source target (environment 2) rfl 4 0 1
      place (inventory 2) 128 8 128).isOk = true := by
  apply ConstructedQuantumCoverage.complete_allocated source target (environment 2) rfl 4 0 1
    place (inventory 2) 128 8 128 allocated
    ⟨code, source.progBody.getD .nop, 0, 4⟩ (header 2)
    (classical := target.progC.getD (.lit 0)) (physical := target.progAnc.getD (.lit 0))
  · dsimp only [allocated]; rw [code_eq]; decide +kernel
  · dsimp only [allocated]; rw [code_eq]; exact rankCertificate.signed_consistent
  · have rank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan receipt.code) +
        receipt.code.k = receipt.code.n := by
      rw [code_eq]
      exact rankCertificate.rank_correct
    exact rank
  · dsimp only [allocated]; rw [program_eq]; exact source_requirements 2
  · exact ReservationTraversal.Windows.empty {}
  · rfl
  · rfl
  · decide +kernel
  · dsimp only [allocated]; rw [code_eq]
    exact FlatAncillaLayout.inventory_valid "LogicalAncilla" 4
  · dsimp only [allocated]; rw [code_eq, tree_eq]; exact action_requirements 2
  · exact (show source.progQubits = some (.lit 0) from rfl)
  · change 0 + 0 ≤ 0; decide
  · decide
  · decide
  · dsimp only [allocated]; rw [code_eq]; decide
  · intro i hi; omega

def certificate :=
  (DynamicFileQuantum.certify source target (environment 2) rfl 4 0 1
    place (inventory 2) 128 8 128).toOption.get (by
      simpa only [Except.isOk, Except.toBool] using! generated)

theorem correct (budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : AddressedPauliMatrix.Density certificate.inputWidth) :
    let start : GuardedObservation.State (AddressedPauliMatrix.Density 4) :=
      ⟨DynamicFileStructure.initialCursor (environment 2),
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext (environment 2))
        target.body start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    FormalRV.QParamPPM.Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext (environment 2)) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 0)
          (sourceWidth := 1) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean constructed
#verify_clean receipt
#verify_clean code_eq
#verify_clean program_eq
#verify_clean tree_eq
#verify_clean allocations_constructed
#verify_clean allocated
#verify_clean generated
#verify_clean certificate
#verify_clean correct

end FormalRV.CompilerExportTests.AutomaticQuantumCoverage
