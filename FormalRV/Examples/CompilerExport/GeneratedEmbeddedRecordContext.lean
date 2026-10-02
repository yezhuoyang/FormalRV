import FormalRV.Compile.RecordContextLowering
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.EmbeddedRecordContextFixture

/-! The actual nested-shift example retains its measurement loop and record consumers.
Data placement changes at each embedding, while the prepared virtual ancilla and caller
record survive both returns. -/
namespace FormalRV.CompilerExportTests.GeneratedEmbeddedRecordContext

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open EmbeddedRecordContextFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_embedded_record_context.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/EmbeddedRecordContextFixture.qec"

theorem source_fresh : some freshSource = EmbeddedRecordContextFixture.sourceText := rfl

theorem target_fresh : freshTarget = EmbeddedRecordContextFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource EmbeddedRecordContextFixture.source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta freshSource
  simp only [String.toList_ofList]
  rfl

theorem target_associated : ArtifactSurface.checkTarget freshTarget target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta freshTarget
  simp only [String.toList_ofList]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate, String.toList_append, target]
  all_goals rfl

def source := EmbeddedRecordContextFixture.source.progBody.getD .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordContextLowering.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface :
    (compiled.1.instructions.flatMap (ArtifactSurface.program 0)).filter
        (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p']) =
      ArtifactSurface.program 0 target.body := by decide +kernel

def environment (n shift : Nat) : Environment :=
  EnvironmentTransport.bind (ScopedLoopExit.environment n) "off" shift

theorem initial (n shift : Nat) : ScopedSparseReplay.Invariant cfg offset 0 (environment n shift)
    (CheckedExecution.sourceContext (environment n shift)) empty ({} : Cursor) := by
  refine ⟨Nat.zero_le _, ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    rfl

theorem initial_floors (n shift : Nat) :
    ScopedResourceContext.Invariant cfg (environment n shift) offset empty ({} : Cursor) := by
  have original := ScopedLoopExit.initial_floors n
  exact ⟨by simp, by simp [environment, EnvironmentTransport.bind, ScopedLoopExit.environment],
    by simp [environment, EnvironmentTransport.bind, ScopedLoopExit.environment],
    by simp [environment, EnvironmentTransport.bind, ScopedLoopExit.environment], original.names⟩

theorem initial_names (n shift : Nat) : ChoiceSpine.Fresh (environment n shift) :=
  ScopedLoopEnvironment.names (ScopedLoopExit.environment n) "off" shift (by decide)
    (ScopedLoopExit.initial_names n)

theorem certified (n shift fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (environment n shift)) source)
        (compiled.2.tree (environment n shift)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (environment n shift)
        compiled.1.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.2.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (RelocatedSurgerySyntax.context (environment n shift)) compiled.1.instructions =
            .ok (compiled.2.tree (environment n shift)) := by
  have ready : PlacedAllocation.Ready (environment n shift) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, checked, _, _, _, tracked, decoded⟩ := compiled.2.certifies
    (environment n shift) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial n shift)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial_floors n shift)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (initial n shift))
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (initial_names n shift) fuel
  exact ⟨certificate, checked, tracked, decoded⟩

def checkTarget (file : File) (n shift : Nat) : Bool :=
  match file.codes with
  | [code] =>
      match GuardedTargetExecution.expand file.gadgets 64 8
          (CheckedExecution.targetContext (environment n shift)) file.body.spine with
      | .error _ => false
      | .ok actual => (SparseReplay.certifyAll code file.mergedDecls [{}]
          (SourceExecution.expand [] 8
            (CheckedExecution.sourceContext (environment n shift)) source) actual).isSome
  | _ => false

theorem zero_shift : checkTarget target 0 0 = true := by decide +kernel

theorem nonzero_shift : checkTarget target 1 3 = true := by decide +kernel

theorem longer_loop : checkTarget target 3 7 = true := by decide +kernel

def wrongFrames (kind : FormalRV.PPM.Prog.PKind) (patch : Nat) : Prog → Prog
  | .stmt (.condFrame selectors factors) =>
      .stmt (.condFrame selectors (factors.map fun f ↦
        if f.lfam = "LogicData" ∧ f.lkind = kind then { f with patch := .lit patch } else f))
  | .seq a b => .seq (wrongFrames kind patch a) (wrongFrames kind patch b)
  | .forRange name lo hi body => .forRange name lo hi (wrongFrames kind patch body)
  | .guard selectors body => .guard selectors (wrongFrames kind patch body)
  | other => other

theorem lost_inner_placement_refused :
    checkTarget { target with body := wrongFrames .x 0 target.body } 0 0 = false := by
  decide +kernel

theorem lost_caller_placement_refused :
    checkTarget { target with body := wrongFrames .z 4 target.body } 1 3 = false := by
  decide +kernel

theorem missing_declaration_refused :
    (RecordContextLowering.lower cfg [] offset 0 1 0 start [] [] source).isSome = false := by
  decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean emitted_surface
#verify_clean initial
#verify_clean initial_floors
#verify_clean initial_names
#verify_clean certified
#verify_clean zero_shift
#verify_clean nonzero_shift
#verify_clean longer_loop
#verify_clean lost_inner_placement_refused
#verify_clean lost_caller_placement_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedEmbeddedRecordContext
