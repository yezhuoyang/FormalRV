import FormalRV.Examples.CompilerExport.GuardedLoopTraversal
import FormalRV.Compile.FileCertificate.TraversalCoverage

/-! Reservation, record and canonical-port checks for every trip of the actual guarded loop.
Both outcomes reserve the same two logical blocks, including when a port is inactive. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Loop

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def reservations (indices : List Nat) : DynamicFileScope.Bands :=
  { physical := indices.flatMap (fun i ↦ [(i * 3, i * 3 + 1),
      (i * 3 + 1, i * 3 + 3), (i * 3 + 3, i * 3 + 3)])
    records := indices.map (fun i ↦ (i * 2, i * 2 + 2))
    syndrome := indices.map (fun _ ↦ (0, 0))
    logical := indices.flatMap (fun i ↦ [(i * 2, i * 2 + 1), (i * 2 + 1, i * 2 + 2)]) }

theorem collected (count : Nat) :
    DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count)) =
      reservations (List.range count) := by
  have aux (indices : List Nat) : DynamicFileScope.collect (GuardedTargetExecution.atoms
      (GuardedTargetExecution.sequence (indices.map (bodyTree count)))) =
      reservations indices := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        simp [GuardedTargetExecution.sequence, GuardedTargetExecution.atoms, bodyTree,
          GuardedCycle.targetBody, DynamicFileScope.collect, protocol, raw, targetBody, target,
          Prog.spine, readPrefix, ValidationTraversal.CallFrame.protocol,
          ValidationTraversal.offsetBand, Band.at, Environment.eval, inside, nexpr_eval,
          ih, reservations]
  simpa [tree, GuardedTargetExecution.atoms] using! aux (List.range count)

theorem source_bounds (count : Nat) : DynamicFileScope.sourceBounds 0 (expanded count) = true := by
  exact (source_requirements count).bounds.1

theorem canonical (count : Nat) : CanonicalPreparation.check 0 1 (expanded count) = true := by
  exact (source_requirements count).bounds.2

theorem header (count : Nat) :
    ValidationTraversal.validateHeader source target (environment count) =
      .ok ⟨code, source.progBody.getD .nop, 0, count * 2⟩ := by cbv

theorem scope (count : Nat) : DynamicFileScope.check source target (environment count)
    (expanded count) (tree count) = true := by
  apply TraversalCoverage.scope source target (environment count) (expanded count) (tree count)
    ⟨code, source.progBody.getD .nop, 0, count * 2⟩ (header count) rfl rfl
    (source_bounds count) (tree_reservations count)
  · exact ReservationTraversal.Windows.empty {}
  · simp [ReservationTraversal.Ordered, start, environment, Environment.eval,
      nexpr_eval]

#verify_clean collected
#verify_clean source_bounds
#verify_clean canonical
#verify_clean header
#verify_clean scope

end FormalRV.CompilerExportTests.GuardComposition.Loop
