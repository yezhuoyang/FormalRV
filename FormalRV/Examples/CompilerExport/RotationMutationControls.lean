import FormalRV.Compile.FileCertificate.DynamicFileQuantum
import FormalRV.Examples.CompilerExport.RotationFixtures
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Mutations of actual symbolic rotation exports must fail the common replay matcher.
Completeness of replay production makes rejection an impossibility result for a quantum receipt. -/
namespace FormalRV.CompilerExportTests.RotationMutationControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation AddressedPauliMatrix

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def environment : Environment := { vars := [("e", 5)] }

-- M5 admits exact-width translations; undeclared shifted bands must still fail file scope.
def check (source : SourceFile) (target : File) : Bool :=
  match GuardedTargetExecution.expand target.gadgets 256 8
      (CheckedExecution.targetContext environment) target.body.spine with
  | .error _ => false
  | .ok tree =>
    (DynamicReplayProducer.certifyAll FormalRV.Examples.CompilerExport.CodeRankControls.surface3
      target.mergedDecls [DynamicFileStructure.initialCursor environment]
      (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext environment)
        (source.progBody.getD .nop)) tree).isSome &&
      DynamicFileScope.check source target environment
        (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext environment)
          (source.progBody.getD .nop)) tree

theorem receipt_requires_check (source : SourceFile) (target : File)
    (code : target.codes = [FormalRV.Examples.CompilerExport.CodeRankControls.surface3])
    {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    (c : DynamicFileQuantum.Certificate source target environment width dataCapacity
      sourceWidth place inventory 256 8 256) : check source target = true := by
  have hc : c.structural.code = FormalRV.Examples.CompilerExport.CodeRankControls.surface3 := by
    exact List.singleton_inj.mp (c.structural.codeDeclared.symm.trans code)
  have h := DynamicReplayProducer.certifyAll_complete c.structural.replay.plan (by simp)
  unfold check
  rw [show GuardedTargetExecution.expand target.gadgets 256 8
    (CheckedExecution.targetContext environment) target.body.spine =
    .ok c.structural.tree from c.structural.expanded]
  rw [hc] at h
  rw [c.structural.sourceBody, Option.getD_some]
  simpa only [Bool.and_eq_true] using! And.intro h c.structural.scope

def mutations : List (SourceFile × File) :=
  [(RotationWrongSign.source, RotationWrongSign.target),
   (RotationWrongExponent.source, RotationWrongExponent.target),
   (RotationWrongMagic.source, RotationWrongMagic.target),
   (RotationWrongAncilla.source, RotationWrongAncilla.target),
   (RotationWrongRecords.source, RotationWrongRecords.target),
   (RotationWrongRounds.source, RotationWrongRounds.target),
   (RotationWrongAxis.source, RotationWrongAxis.target),
   (RotationWrongLogical.source, RotationWrongLogical.target),
   (RotationLostOperation.source, RotationLostOperation.target)]

theorem all_rejected : ∀ pair ∈ mutations, check pair.1 pair.2 = false := by
  decide +kernel

theorem no_quantum_receipt (pair : SourceFile × File) (member : pair ∈ mutations)
    (width dataCapacity sourceWidth : Nat) (place : Placement) (inventory : List GroundFactor) :
    ¬ Nonempty (DynamicFileQuantum.Certificate pair.1 pair.2 environment width dataCapacity
      sourceWidth place inventory 256 8 256) := by
  rintro ⟨c⟩
  have declared : ∀ pair ∈ mutations,
      pair.2.codes = [FormalRV.Examples.CompilerExport.CodeRankControls.surface3] := by
    decide +kernel
  have yes := receipt_requires_check pair.1 pair.2 (declared pair member) c
  have no := all_rejected pair member
  rw [no] at yes
  cases yes

#verify_clean receipt_requires_check
#verify_clean all_rejected
#verify_clean no_quantum_receipt

end FormalRV.CompilerExportTests.RotationMutationControls
