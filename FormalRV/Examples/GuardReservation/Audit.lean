import FormalRV.Compile.Lowering.Loops.LoopReservation
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText

/-!
# Name-independent reservation of a guard loop

This module checks the actual public QEC input `NamedLoop.qec`, whose loop is named `rv_g0`; its
reservation must not depend on that name. It reads the `input` (`parsed`), finds its loop (`firstLoop`,
`actual_loop`), and proves that the loop reserves three trips (`actual_extent`) whose bands are separated
from the later allocation (`actual_trip_separation`). Native regression tests compile this saved syntax
through both public AST and text paths.
-/

namespace FormalRV.Examples.GuardReservation
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def inputText from "FormalRV/Examples/GuardReservation/NamedLoop.qec"

theorem parsed : (ArtifactRead.target inputText).isSome = true := by decide +kernel

noncomputable def input : File :=
  (ArtifactRead.target inputText).get (by simpa using! parsed)

def firstLoop : Prog → Option (String × IdxExpr × IdxExpr)
  | .forRange name lo hi _ => some (name, lo, hi)
  | .seq a _ => firstLoop a
  | _ => none

theorem actual_loop : firstLoop input.body = some ("rv_g0", .lit 0, .lit 3) := by
  decide +kernel

theorem actual_extent :
    (firstLoop input.body).map (fun (_, lo, hi) ↦ LoopReservation.reserved true lo hi) =
      some (.lit 3) := by rw [actual_loop]; decide +kernel

theorem actual_trip_separation (i : Nat) (inside : i < 3) :
    TranslationValidation.disjoint (ResourcePitch.band 0 1 i (0, 1)) (3, 4) := by
  have result := LoopReservation.later_allocation_separated true (.lit 0) (.lit 3)
    (fun _ ↦ 0) [] 0 1 i 1 inside (by decide : (0, 1).2 ≤ 1)
  simpa [LoopReservation.three_trips_preserved, nexpr_eval] using! result

#verify_clean parsed
#verify_clean actual_loop
#verify_clean actual_extent
#verify_clean actual_trip_separation
end FormalRV.Examples.GuardReservation
