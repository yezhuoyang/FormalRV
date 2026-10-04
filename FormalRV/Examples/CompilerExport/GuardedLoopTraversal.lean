import FormalRV.Examples.CompilerExport.GuardedLoopExpansion
import FormalRV.Compile.Source.SourceLeafBounds
import FormalRV.Compile.Lowering.Resources.ReservationTraversal

/-! The actual guarded-loop artifact instantiates both generic syntax inductions for every
trip count. A skipped overwrite still owns its reserved band; it never changes the loop pitch. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Loop

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation ReservationTraversal
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem source_requirements (count : Nat) :
    SourceTraversal.All (SourceTraversal.LeafBounds 0 0 1) source.gadgets 8
      (CheckedExecution.sourceContext (environment count)) (source.progBody.getD .nop) := by
  apply SourceTraversal.All.range
  intro i hi
  apply SourceTraversal.All.seq
  · exact .atom (by trivial) (SourceLeafBounds.preparation .tState (by exact Nat.le_refl 1))
  · apply SourceTraversal.All.seq
    · apply SourceTraversal.All.atom (by trivial)
      apply SourceLeafBounds.measurement
      intro f hf
      have same := List.mem_singleton.mp hf
      subst f
      exact Nat.zero_lt_succ 0
    · exact .guard (.atom (by trivial)
        (SourceLeafBounds.preparation .yState (by exact Nat.le_refl 1)))

def start (i : Nat) : Bases := ⟨i * 3, i * 2, 0, i * 2⟩
def afterT (i : Nat) : Bases := ⟨i * 3, i * 2, 0, i * 2 + 1⟩
def afterMeasurement (i : Nat) : Bases := ⟨i * 3 + 3, i * 2 + 2, 0, i * 2 + 1⟩

theorem t_window (i : Nat) : Windows (start i) (afterT i)
    (DynamicFileScope.collect [.preparation .tState "LogicalAncilla" (i * 2, i * 2 + 1)]) := by
  constructor <;> simp [start, afterT, Ordered, Window, DynamicFileScope.collect]

theorem measurement_window (count i : Nat) : Windows (afterT i) (afterMeasurement i)
    (DynamicFileScope.collect [.measurement (inside count i) protocol]) := by
  have shape : DynamicFileScope.collect [.measurement (inside count i) protocol] =
      ⟨[(i * 3, i * 3 + 1), (i * 3 + 1, i * 3 + 3), (i * 3 + 3, i * 3 + 3)],
        [(i * 2, i * 2 + 2)], [(0, 0)], []⟩ := by
    simp [DynamicFileScope.collect, protocol, raw, targetBody, target, Prog.spine, readPrefix,
      ValidationTraversal.CallFrame.protocol, ValidationTraversal.offsetBand,
      Band.at, Environment.eval, inside, nexpr_eval]
  rw [shape]
  constructor <;> simp [afterT, afterMeasurement, Ordered, Window, disjoint]

theorem y_window (i : Nat) : Windows (afterMeasurement i) (start (i + 1))
    (DynamicFileScope.collect
      [.preparation .yState "LogicalAncilla" (i * 2 + 1, i * 2 + 2)]) := by
  constructor <;> simp [start, afterMeasurement, Ordered, Window, DynamicFileScope.collect,
    Nat.add_mul]

theorem body_reservations (count i : Nat) :
    ReservationTraversal.Derivation (start i) (bodyTree count i) (start (i + 1)) := by
  apply ReservationTraversal.Derivation.seq (.atom (t_window i))
  apply ReservationTraversal.Derivation.seq (.atom (measurement_window count i))
  apply ReservationTraversal.Derivation.seq
  · exact .guard (.seq (.atom (y_window i)) (.skip _))
  · exact .skip _

theorem tree_reservations (count : Nat) :
    ReservationTraversal.Derivation {} (tree count) (start count) := by
  have repeated := ReservationTraversal.sequence start (bodyTree count) count
    (fun i _ ↦ body_reservations count i)
  exact .seq repeated (.skip _)

#verify_clean source_requirements
#verify_clean t_window
#verify_clean measurement_window
#verify_clean y_window
#verify_clean body_reservations
#verify_clean tree_reservations

end FormalRV.CompilerExportTests.GuardComposition.Loop
