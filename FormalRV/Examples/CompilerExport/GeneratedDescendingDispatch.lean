import FormalRV.Compile.Lowering.RecordCompiler.RecursiveRecordCompiler
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.DescendingReturnFixture
import FormalRV.Examples.CompilerExport.DescendingResourcesFixture
import FormalRV.Examples.CompilerExport.DescendingNestedFixture

/-! The actual descending programs use one common compiler call. All sizing, two-binder
admission, exact histories, caller returns and emitted derivations are constructed by that
walk. These generated-program theorems quantify over every natural n and sufficient budget;
raw-text association and whole-file quantum composition retain their separate boundaries. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingDispatch

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 600000

def start := RecordContextLowering.initial offset 0 empty

def rendered (program : FormalRV.QParamQEC.Syntax.Prog) :=
  (ArtifactSurface.program 0 program).filter
    (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p'])

theorem root (d : RecordCompilerCertificate.Receipt cfg [] offset 0 1 [] decls 0
    start source output) (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (d.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        output.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) output.instructions =
            .ok (d.tree (ScopedLoopExit.environment n)) := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, checked, _, _, _, tracked, _, decoded⟩ := d.certifies_context
    (ScopedLoopExit.environment n)
    (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (ScopedLoopExit.initial n))
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  exact ⟨certificate, checked, tracked, decoded⟩

#verify_clean root

namespace Caller

open DescendingReturnFixture (target)

def source := DescendingReturnFixture.source.progBody.getD .nop

def candidate :=
  RecursiveRecordCompiler.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface : rendered (ScopedControlLowering.pack compiled.1.instructions) =
    rendered target.body := by decide +kernel

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (compiled.2.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        compiled.1.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.2.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) compiled.1.instructions =
            .ok (compiled.2.tree (ScopedLoopExit.environment n)) := root compiled.2 n fuel

#verify_clean accepted
#verify_clean emitted_surface
#verify_clean certified

end Caller

namespace Resources

open DescendingResourcesFixture (target)

def source := DescendingResourcesFixture.source.progBody.getD .nop

def candidate :=
  RecursiveRecordCompiler.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface : rendered (ScopedControlLowering.pack compiled.1.instructions) =
    rendered target.body := by decide +kernel

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (compiled.2.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        compiled.1.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.2.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) compiled.1.instructions =
            .ok (compiled.2.tree (ScopedLoopExit.environment n)) := root compiled.2 n fuel

#verify_clean accepted
#verify_clean emitted_surface
#verify_clean certified

end Resources

namespace Nested

open DescendingNestedFixture (target)

def source := DescendingNestedFixture.source.progBody.getD .nop

def candidate :=
  RecursiveRecordCompiler.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface : rendered (ScopedControlLowering.pack compiled.1.instructions) =
    rendered target.body := by decide +kernel

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (compiled.2.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        compiled.1.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.2.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) compiled.1.instructions =
            .ok (compiled.2.tree (ScopedLoopExit.environment n)) := root compiled.2 n fuel

#verify_clean accepted
#verify_clean emitted_surface
#verify_clean certified

end Nested

end FormalRV.CompilerExportTests.GeneratedDescendingDispatch
