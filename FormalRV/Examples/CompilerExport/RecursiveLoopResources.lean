import FormalRV.Compile.Execution.DynamicFileScope
import FormalRV.Compile.Admission.RankedCallCertificate
import FormalRV.Examples.CompilerExport.RecursiveLoopFixture
import FormalRV.Examples.CompilerExport.RecursiveLoopOverlapFixture

/-! An archived native export overlaps recursive loop children. Fresh native output uses
loop multiplicity in its recursive reservation. These finite checks complement the uniform
recurrence lemmas; they do not assert whole-program quantum correctness. -/
namespace FormalRV.CompilerExportTests.RecursiveLoopResources

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def physical (target : File) (depth : Nat) : Option (List TargetExecution.Pair) := do
  let tree ← (GuardedTargetExecution.expand target.gadgets 512 (depth + 1)
    { environment := { vars := [("n", depth)] } } target.body.spine).toOption
  return (DynamicFileScope.collect (GuardedTargetExecution.atoms tree)).physical

theorem old_decodes : (physical RecursiveLoopOverlapFixture.target 2).isSome = true := by
  decide +kernel

theorem old_overlaps :
    ¬ ((physical RecursiveLoopOverlapFixture.target 2).get old_decodes).Pairwise
      TranslationValidation.disjoint := by decide +kernel

def separated (target : File) (depth : Nat) : Bool :=
  match physical target depth, target.progAnc with
  | some bands, some width => DynamicFileScope.checkBands
      (width.eval (fun name ↦ if name = "n" then depth else 0) []) bands
  | _, _ => false

theorem fixed_disjoint : ∀ depth ∈ List.range 5,
    separated RecursiveLoopFixture.target depth = true := by decide +kernel

def rank := RankedCallCertificate.generate RecursiveLoopFixture.source.gadgets "walk"
theorem rank_accepted : rank.isSome = true := by decide +kernel

theorem source_ready (ctx : FormalRV.QParamPPM.Instrument.Context) :
    SourceFuel.ready (SourceExecution.expand RecursiveLoopFixture.source.gadgets
      (ctx.index (.var (rank.get rank_accepted).rank)) ctx
      (rank.get rank_accepted).gadget.body) = true :=
  (rank.get rank_accepted).body_ready ctx

#verify_clean old_decodes
#verify_clean old_overlaps
#verify_clean fixed_disjoint
#verify_clean rank_accepted
#verify_clean source_ready

end FormalRV.CompilerExportTests.RecursiveLoopResources
