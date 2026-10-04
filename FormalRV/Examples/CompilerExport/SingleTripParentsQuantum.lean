import FormalRV.Examples.CompilerExport.ScopedLoopParentsFixture
import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Compile.Register.FlatAncillaLayout
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Uniform quantum regression for the saved OCaml target of the imported-T/fresh-Y example.
The emitted file is certified independently of the reference lowering. This connects this
actual artifact to the ideal code/preparation backend, not the general OCaml implementation. -/
namespace FormalRV.CompilerExportTests.SingleTripParentsQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open FormalRV.Examples.CompilerExport
open ScopedLoopParentsFixture (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def inventory := FlatAncillaLayout.inventory "LogicalAncilla" 2
def place : Placement := fun address wire ↦ 7 * address.2 + wire
def environment (n : Nat) : Environment := { vars := [("n", n)] }
def actual (n : Nat) := FileQuantum.certify source target (environment n) rfl
  14 0 2 place inventory 32 8 32

def tree (n : Nat) := (GuardedTargetExecution.expand target.gadgets 32 8
  (CheckedExecution.targetContext (environment n)) target.body.spine).toOption.getD .skip

theorem successful {α : Type} (result : Except String α) (accepted : result.isOk = true) :
    ∃ value, result = .ok value := by
  cases result with
  | error message => cases accepted
  | ok value => exact ⟨value, rfl⟩

theorem successful_option {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : result.toOption.isSome = true := by
  cases result with
  | error message => cases accepted
  | ok value => rfl

theorem structure_accepted (n : Nat) :
    (FileStructure.certify source target (environment n) 14 place inventory 32 8 32).isOk =
      true := by
  apply FileStructure.certify_complete source target (environment n) 14 place inventory
    32 8 32 (code := CodeInterpretation.steane) (body := source.progBody.getD .nop)
    (tree := tree n)
  · change (ValidationTraversal.validateHeader source target (environment 0)).isOk = true
    decide +kernel
  · rfl
  · decide +kernel
  · exact CodeRankControls.steaneCertificate.signed_consistent
  · exact CodeRankControls.steaneCertificate.rank_correct
  · rfl
  · rfl
  · change (SparseReplay.certifyAll CodeInterpretation.steane target.mergedDecls
      [DynamicFileStructure.initialCursor (environment 0)]
      (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment 0))
        (source.progBody.getD .nop)) (tree 0)).isSome = true
    decide +kernel
  · have header : ValidationTraversal.validateHeader source target (environment n) =
        .ok ⟨CodeInterpretation.steane, source.progBody.getD .nop, 0, 2⟩ := by
      change ValidationTraversal.validateHeader source target (environment 0) = _
      rfl
    simp only [DynamicFileScope.check, header]
    change (true && DynamicFileScope.checkBands 43 [(0, 1), (1, 7), (7, 43)] &&
      DynamicFileScope.checkBands 36 [(0, 6)] &&
      DynamicFileScope.checkBands 36 [(0, 36)] &&
      DynamicFileScope.checkBands 2 [(0, 1), (1, 2)]) = true
    decide +kernel
  · decide +kernel
  · change (GuardedTargetExecution.atoms (tree 0)).all
      (DynamicFileStructure.checkAction CodeInterpretation.steane 14 place inventory) = true
    decide +kernel

theorem sparse_accepted (n : Nat) :
    (FileQuantum.certifySparse source target (environment n) rfl 14 0 2 place inventory
      32 8 32).isOk = true := by
  obtain ⟨receipt, hs⟩ := successful _ (structure_accepted n)
  have code : receipt.code = CodeInterpretation.steane :=
    (List.cons.inj receipt.codeDeclared).1.symm
  have body : receipt.body = source.progBody.getD .nop := by
    rw [receipt.sourceBody]; rfl
  apply FileQuantum.certifySparse_complete source target (environment n) rfl
    14 0 2 place inventory 32 8 32 receipt hs (declared := .lit 0)
  · rfl
  · exact Nat.le_refl 0
  · exact Nat.zero_le 2
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · rw [body]
    change CanonicalPreparation.check 0 2
      (SourceExecution.expand source.gadgets 8
        (CheckedExecution.sourceContext (environment 0)) (source.progBody.getD .nop)) = true
    decide +kernel
  · rw [code]
    change (CursorLogicalLayout.generate CodeInterpretation.steane 0 2 inventory
      (DynamicFileStructure.initialCursor (environment 0)).ports).isOk = true
    decide +kernel

theorem accepted (n : Nat) : (actual n).toOption.isSome = true := by
  exact successful_option _ (FileQuantum.sparse_complete source target (environment n) rfl
    14 0 2 place inventory 32 8 32 (sparse_accepted n))

theorem layout : layoutValid 14 7 place inventory = true := by
  decide +kernel

theorem generated (n : Nat) : ∃ receipt, actual n = .ok receipt :=
  successful _ (FileQuantum.sparse_complete source target (environment n) rfl
    14 0 2 place inventory 32 8 32 (sparse_accepted n))

noncomputable def certificate (n : Nat) := Classical.choose (generated n)

theorem certificate_generated (n : Nat) : actual n = .ok (certificate n) :=
  Classical.choose_spec (generated n)

theorem correct (n budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 14) :=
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

def omitHelper : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.prepPlus _) => .skip
  | .seq first second => .seq (omitHelper first) (omitHelper second)
  | .forRange binder lo hi body => .forRange binder lo hi (omitHelper body)
  | .guard selectors body => .guard selectors (omitHelper body)
  | body => body

theorem missing_plus_refused (n : Nat) :
    (FileQuantum.certify source { target with body := omitHelper target.body } (environment n)
      rfl 14 0 2 place inventory 32 8 32).isOk = false := by
  have refused : (GuardedTargetExecution.expand target.gadgets 32 8
      (CheckedExecution.targetContext (environment n)) (omitHelper target.body).spine).isOk =
        false := by
    change (GuardedTargetExecution.expand target.gadgets 32 8
      (CheckedExecution.targetContext (environment 0)) (omitHelper target.body).spine).isOk = false
    decide +kernel
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨receipt, _⟩ := successful _ accepted
  rw [receipt.structural.expanded] at refused
  cases refused

#verify_clean successful
#verify_clean successful_option
#verify_clean structure_accepted
#verify_clean sparse_accepted
#verify_clean accepted
#verify_clean layout
#verify_clean generated
#verify_clean certificate_generated
#verify_clean correct
#verify_clean missing_plus_refused

end FormalRV.CompilerExportTests.SingleTripParentsQuantum
