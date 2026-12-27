import FormalRV.Compile.Lowering.Walk.Effect.EffectLoopEntry
import FormalRV.Compile.Lowering.Calls.OpaqueRecords
import FormalRV.Examples.CompilerExport.EffectLoopFixture
import FormalRV.Examples.CompilerExport.RecursiveEffectSnapshot
import FormalRV.Examples.CompilerExport.RecursiveReturnEffectSnapshot

/-! Actual compiler regressions for inferred effects. The negative snapshot was generated with
the previous export-based loop query restored in an isolated compiler copy; the production
compiler now refuses that source. The positive fixture retains its loop and gadget call. -/
namespace FormalRV.CompilerExportTests.EffectContexts

open FormalRV.Compile FormalRV.QParamPPM
open SourceEffects EffectInference
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem recursive_effect : lookup (infer RecursiveEffectSnapshot.source.gadgets) "recurse" =
    (⟨false, true, false⟩ : Flags) := by decide +kernel

theorem positive_effect : lookup (infer EffectLoopFixture.source.gadgets) "touch" =
    (⟨false, false, true⟩ : Flags) := by decide +kernel

theorem insufficient_search :
    lookup (inferWith RecursiveEffectSnapshot.source.gadgets 0) "recurse" = Flags.top := by
  decide +kernel

theorem forged_no_writes_rejected : check RecursiveEffectSnapshot.source.gadgets
    [("recurse", {})] = false := by decide +kernel

theorem old_target_decodes :
    (GuardedTargetExecution.expand RecursiveEffectSnapshot.target.gadgets 192 8
      (CheckedExecution.targetContext {}) RecursiveEffectSnapshot.target.body.spine).isOk =
      true := by decide +kernel

theorem old_context_rejected :
    (ConstructedTraversal.certify RecursiveEffectSnapshot.source RecursiveEffectSnapshot.target
      {} 8 192).isSome = false := by decide +kernel

theorem current_context_accepted :
    (ConstructedTraversal.certify EffectLoopFixture.source EffectLoopFixture.target
      {} 8 192).isSome = true := by decide +kernel

def receipt := (ConstructedTraversal.certify EffectLoopFixture.source EffectLoopFixture.target
  {} 8 192).get current_context_accepted

theorem actual_effect_sound :
    Branches (body (lookup (infer EffectLoopFixture.source.gadgets)) receipt.program)
      [DynamicFileStructure.initialCursor {}] receipt.sourceReceipt.after :=
  constructed_sound receipt

def imported (reg : CReg) : SymbolicRecordLookup.Entry :=
  ⟨reg, .lit 0, ⟨.lit 0, .lit 2⟩, true⟩

theorem recursive_import_blocked :
    SymbolicRecordLookup.resolve .c (.lit 0)
      ([imported .c].map (EffectLoopEntry.record
        (lookup (infer RecursiveEffectSnapshot.source.gadgets) "recurse"))) = .error () := by
  decide +kernel

theorem unaffected_import_retained :
    SymbolicRecordLookup.resolve .c (.lit 0)
      ([imported .c, imported .m].map (EffectLoopEntry.record
        (lookup (infer EffectLoopFixture.source.gadgets) "touch"))) =
      .ok (some ⟨.lit 0, .lit 2⟩) := by decide +kernel

theorem affected_namespace_blocked :
    SymbolicRecordLookup.resolve .m (.lit 0)
      ([imported .c, imported .m].map (EffectLoopEntry.record
        (lookup (infer EffectLoopFixture.source.gadgets) "touch"))) = .error () := by
  decide +kernel

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- This family changes the loop bound without enumerating any trips. Its source call may
write m[0], but no iteration or return can replace the imported c[0] selector. -/
theorem arbitrary_loop_selector (count : FormalRV.Shor.Program.GateLang.GExpr)
    (d : SourceComposition.Derivation code decls EffectLoopFixture.source.gadgets fuel ctx
      (.forRange "i" (.lit 0) count (.call "touch" [] (.gen (.var "#i")))) before target after)
    (env : Environment)
    (tracked : ∀ c ∈ before, RecordComposition.Tracks env [imported .c, imported .m] c) :
    ∀ c ∈ after, c.records.lookup .c 0 = some (0, 2) := by
  exact EffectLoopEntry.inferred_selector d env [imported .c, imported .m] tracked
    .c (.lit 0) ⟨.lit 0, .lit 2⟩ (by simpa only [body] using! unaffected_import_retained)

theorem arbitrary_loop_ports (count : FormalRV.Shor.Program.GateLang.GExpr)
    (d : SourceComposition.Derivation code decls EffectLoopFixture.source.gadgets fuel ctx
      (.forRange "i" (.lit 0) count (.call "touch" [] (.gen (.var "#i")))) before target after)
    (env : Environment) (exports : List SymbolicPorts.Export)
    (tracked : ∀ c ∈ before, SymbolicPorts.Tracks env c.family exports c.addressing.ancilla) :
    ∀ c ∈ after, SymbolicPorts.Tracks env c.family exports c.addressing.ancilla := by
  simpa only [body, positive_effect, EffectLoopEntry.ports, Bool.false_eq_true, ite_false] using!
    EffectLoopEntry.inferred_ports d env exports tracked

theorem old_return_decodes :
    (GuardedTargetExecution.expand RecursiveReturnEffectSnapshot.target.gadgets 192 8
      (CheckedExecution.targetContext {}) RecursiveReturnEffectSnapshot.target.body.spine).isOk =
      true := by decide +kernel

theorem old_return_rejected :
    (ConstructedTraversal.certify RecursiveReturnEffectSnapshot.source
      RecursiveReturnEffectSnapshot.target {} 8 192).isSome = false := by decide +kernel

theorem opaque_distant_slot : OpaqueRecords.resolve .c (.lit 999)
    [.opaque .c, .known ⟨.c, .lit 999, ⟨.lit 10, .lit 12⟩, true⟩] = .error () := by
  decide +kernel

theorem opaque_other_register : OpaqueRecords.resolve .m (.lit 999)
    [.opaque .c, .known ⟨.m, .lit 999, ⟨.lit 10, .lit 12⟩, true⟩] =
      .ok (some ⟨.lit 10, .lit 12⟩) := by decide +kernel

theorem definite_write_restores : OpaqueRecords.resolve .c (.lit 0)
    [.known (imported .c), .opaque .c] = .ok (some ⟨.lit 0, .lit 2⟩) := by decide +kernel

theorem rebase_cannot_remove_barrier (args : List (String × IdxExpr)) (base index : IdxExpr) :
    OpaqueRecords.resolve .c index
      (([.opaque .c, .known (imported .c)] : List OpaqueRecords.Export).map
        (OpaqueRecords.rebase args base)) = .error () :=
  OpaqueRecords.rebase_unknown .c args base index _

#verify_clean recursive_effect
#verify_clean positive_effect
#verify_clean insufficient_search
#verify_clean forged_no_writes_rejected
#verify_clean old_target_decodes
#verify_clean old_context_rejected
#verify_clean current_context_accepted
#verify_clean actual_effect_sound
#verify_clean recursive_import_blocked
#verify_clean unaffected_import_retained
#verify_clean affected_namespace_blocked
#verify_clean arbitrary_loop_selector
#verify_clean arbitrary_loop_ports
#verify_clean old_return_decodes
#verify_clean old_return_rejected
#verify_clean opaque_distant_slot
#verify_clean opaque_other_register
#verify_clean definite_write_restores
#verify_clean rebase_cannot_remove_barrier

end FormalRV.CompilerExportTests.EffectContexts
