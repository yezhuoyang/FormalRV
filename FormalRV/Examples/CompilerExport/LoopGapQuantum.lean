import FormalRV.Examples.CompilerExport.LoopGapScope
import FormalRV.Compile.Register.InitialLogicalLayout

/-! Whole-file encoded quantum correctness of the actual OCaml loop output for every natural
trip count. Acceptance, intermediate histories, bounds and layouts are all derived. -/
namespace FormalRV.CompilerExportTests.LoopGapUniform

open FormalRV.Compile FormalRV.QParamPPM LoopGapFixture LoopGap
open TranslationValidation AddressedPauliMatrix
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def block : CertifiedCodeBlock.Certificate code :=
  (LogicalEncoderSearch.generate code).toOption.get (by decide +kernel)

theorem structural (n : Nat) :
    (FileStructure.certify source target (environment n) (width n) place (inventory n)
      32 8 32).isOk = true := by
  apply FileStructure.certify_complete source target (environment n) (width n) place
    (inventory n) 32 8 32 (by rw [header]; rfl) rfl (by decide +kernel)
    block.rank.signed_consistent block.rank.rank_correct rfl
    (derivation n).expands (replay_accepted n) (scope n)
    (FlatAncillaLayout.inventory_layout "LogicalAncilla" (width n)) (actions n)

theorem sparse_accepted (n : Nat) :
    (FileQuantum.certifySparse source target (environment n) rfl (width n) 0 2 place
      (inventory n) 32 8 32).isOk = true := by
  have accepted := structural n
  cases hs : FileStructure.certify source target (environment n) (width n) place
      (inventory n) 32 8 32 with
  | error message => simp [hs, Except.isOk, Except.toBool] at accepted
  | ok receipt =>
      have code_eq : receipt.code = LoopGap.code := by
        have declared := receipt.codeDeclared
        change [LoopGap.code] = [receipt.code] at declared
        simpa only [List.cons.injEq, and_true] using! declared.symm
      apply FileQuantum.certifySparse_complete source target (environment n) rfl
        (width n) 0 2 place (inventory n) 32 8 32 receipt hs rfl
        (by change 0 ≤ 0; omega) (by omega)
        (by change "LogicData" ≠ "LogicalAncilla"; decide)
      · simpa only [expanded, receipt.sourceBody, Option.getD_some] using! (source_checks n).1
      · rw [code_eq]
        exact CursorObservationFamily.generate_complete
          (InitialLogicalLayout.certificate code 0 2 (inventory n)
            (DynamicFileStructure.initialCursor (environment n)).ports rfl
            (by change 0 < 1; decide) (by omega))

def actual (n : Nat) := FileQuantum.certify source target (environment n) rfl
  (width n) 0 2 place (inventory n) 32 8 32

theorem accepted (n : Nat) : (actual n).toOption.isSome = true := by
  have checked : (actual n).isOk = true :=
    FileQuantum.sparse_complete _ _ _ _ _ _ _ _ _ _ _ _ (sparse_accepted n)
  cases result : actual n with
  | error message => simp [result, Except.isOk, Except.toBool] at checked
  | ok receipt => rfl

def certificate (n : Nat) := (actual n).toOption.get (accepted n)

theorem correct (n budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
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

#verify_clean block
#verify_clean structural
#verify_clean sparse_accepted
#verify_clean accepted
#verify_clean correct

end FormalRV.CompilerExportTests.LoopGapUniform
