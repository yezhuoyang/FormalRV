import FormalRV.Examples.CompilerExport.ParameterGap
import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Compile.Target.TargetComposition
import FormalRV.Examples.CompilerExport.ParameterGapFixture

/-! Uniform certification of the actual parameter-branch fixture for every natural parameter.
The retained target loops are decoded compositionally; replay and file checks are derived. -/
namespace FormalRV.CompilerExportTests.ParameterGapUniform
open FormalRV.Compile FormalRV.QParamPPM ParameterGapFixture
open TranslationValidation AddressedPauliMatrix
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def env (n : Nat) : Environment := { vars := [("n", n)] }
def ctx (n : Nat) := CheckedExecution.targetContext (env n)
def p := ((readPrefix (target.body.spine.drop 4)).get (by decide)).1
def t0 : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .tState "LogicalAncilla" (0, 1))) .skip
def t1 : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .yState "LogicalAncilla" (1, 2))) .skip
def tail (n : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .tState "LogicalAncilla" (2,3)))
    (.seq (.atom (.measurement (env n) ((ctx n).frame.protocol (ctx n).logicalFamily p))) .skip)
def tree (n : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - (1 - n)))).map (fun _ ↦ t0)))
    (.seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - (1 - (1 - n))))).map
      (fun _ ↦ t1))) (tail n))
def derivation (n : Nat) : TargetComposition.Derivation target.gadgets 32 8 (ctx n)
    target.body.spine (tree n) := by
  apply TargetComposition.Derivation.range (fun _ ↦ t0)
  · intro i hi
    exact .preparation rfl .nil
  · apply TargetComposition.Derivation.range (fun _ ↦ t1)
    · intro i hi
      exact .preparation rfl .nil
    · exact .preparation rfl (.protocol p .nil)

def expanded (n : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (env n)) (source.progBody.getD .nop)

theorem source_succ (n : Nat) : expanded (n + 1) =
    .seq (.leaf (CheckedExecution.sourceContext (env (n + 1))) (.prepMagic .yState (.lit 0)))
      (.seq (.leaf (CheckedExecution.sourceContext (env (n + 1))) (.prepMagic .tState (.lit 1)))
        (.leaf (CheckedExecution.sourceContext (env (n + 1)))
          (.measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 0, .c⟩))) := by
  simp [expanded, source, SourceExecution.expand, SourceExecution.expandBody,
    CheckedExecution.sourceContext, env, FormalRV.Shor.Program.GateLang.GPred.eval,
    nexpr_eval]

def replayCheck (environment : Environment) (sourceTree : SourceExecution.Action)
    (targetTree : GuardedTargetExecution.Action) : Bool :=
  (SparseReplay.certifyAll ParameterGap.code target.mergedDecls
    [DynamicFileStructure.initialCursor environment] sourceTree targetTree).isSome

theorem replay_accepted (n : Nat) :
    (SparseReplay.certifyAll ParameterGap.code target.mergedDecls
      [DynamicFileStructure.initialCursor (env n)] (expanded n) (tree n)).isSome = true := by
  cases n with
  | zero => decide +kernel
  | succ n =>
      have bound : 1 - (n + 1) = 0 := by omega
      change replayCheck (env (n + 1)) (expanded (n + 1)) (tree (n + 1)) = true
      rw [source_succ]
      simp only [tree, bound]
      rfl

#verify_clean derivation
#verify_clean source_succ
#verify_clean replay_accepted

theorem header (n : Nat) : ValidationTraversal.validateHeader source target (env n) =
    .ok ⟨ParameterGap.code, source.progBody.getD .nop, 0, 3⟩ := by cbv

theorem source_bounds (n : Nat) : CanonicalPreparation.check 0 2 (expanded n) = true := by
  cases n with
  | zero => decide +kernel
  | succ n => rw [source_succ]; rfl

theorem scope (n : Nat) :
    DynamicFileScope.check source target (env n) (expanded n) (tree n) = true := by
  simp only [DynamicFileScope.check, header]
  cases n with
  | zero => decide +kernel
  | succ n =>
      have bound : 1 - (n + 1) = 0 := by omega
      rw [source_succ]
      simp only [tree, bound]
      rfl

theorem actions (n : Nat) : (GuardedTargetExecution.atoms (tree n)).all
    (DynamicFileStructure.checkAction ParameterGap.code 3 ParameterGap.place
      ParameterGap.inventory) = true := by
  cases n with
  | zero => decide +kernel
  | succ n =>
      have bound : 1 - (n + 1) = 0 := by omega
      simp only [tree, bound]
      rfl

theorem structural (n : Nat) :
    (FileStructure.certify source target (env n) 3 ParameterGap.place ParameterGap.inventory
      32 8 32).isOk = true := by
  apply FileStructure.certify_complete source target (env n) 3 ParameterGap.place
    ParameterGap.inventory 32 8 32 (by rw [header]; rfl) rfl (by decide +kernel)
    ParameterGap.block.rank.signed_consistent ParameterGap.block.rank.rank_correct rfl
    (derivation n).expands (replay_accepted n) (scope n) ParameterGap.layout (actions n)

theorem sparse_accepted (n : Nat) :
    (FileQuantum.certifySparse source target (env n) rfl 3 0 2 ParameterGap.place
      ParameterGap.inventory 32 8 32).isOk = true := by
  have accepted := structural n
  cases hs : FileStructure.certify source target (env n) 3 ParameterGap.place
      ParameterGap.inventory 32 8 32 with
  | error message => simp [hs, Except.isOk, Except.toBool] at accepted
  | ok receipt =>
      have code_eq : receipt.code = ParameterGap.code := by
        have declared := receipt.codeDeclared
        change [ParameterGap.code] = [receipt.code] at declared
        simpa only [List.cons.injEq, and_true] using! declared.symm
      apply FileQuantum.certifySparse_complete source target (env n) rfl 3 0 2
        ParameterGap.place ParameterGap.inventory 32 8 32 receipt hs rfl
        (by change 0 ≤ 0; omega) (by omega)
        (by change "LogicData" ≠ "LogicalAncilla"; decide)
      · simpa only [expanded, receipt.sourceBody, Option.getD_some] using! source_bounds n
      · rw [code_eq]
        change (CursorLogicalLayout.generate ParameterGap.code 0 2 ParameterGap.inventory
          (DynamicFileStructure.initialCursor {}).ports).isOk = true
        decide +kernel

#verify_clean header
#verify_clean source_bounds
#verify_clean scope
#verify_clean actions
#verify_clean structural
#verify_clean sparse_accepted

def actual (n : Nat) := FileQuantum.certify source target (env n) rfl 3 0 2
  ParameterGap.place ParameterGap.inventory 32 8 32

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
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor (env n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (env n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) source.gadgets fuel
        (CheckedExecution.sourceContext (env n)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 0) (sourceWidth := 2)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

#verify_clean accepted
#verify_clean correct

end FormalRV.CompilerExportTests.ParameterGapUniform
