import FormalRV.Examples.GE2021Round.Trace
import FormalRV.QParamSpecSys.Materialize.MaterializeInversion
import FormalRV.QParamSpecSys.CallMemory.BorrowedInputParts

/-! Recover the exact extraction leaf from the saved enclosing source expansion. No second
materialization or ownership proof of its 6,084 primitives is needed. -/
namespace FormalRV.Examples.GE2021Round.LeafInput
open FormalRV.System.SysProg QParamSpecSys Resource
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.borrowedAssembly.progressFile "compiler/_scratch/resource-review/ge2021-round-borrowed.txt"

def decoder : SysOp where
  kind := .decodeSyndrome (.lit 1)
  qubits := []
  startAt := ⟨.lit 353800, .ns⟩
  reads := [⟨.lit 0, .lit 727, .syndrome⟩]
def gadget : SysGadget :=
  (program.gadgets.find? (fun g ↦ g.name == "surfaceRound")).get (by rfl)
def leafOps := raw.take 6084

theorem partition : raw = leafOps ++ [decoder] :=
  (List.take_append_drop 6084 raw).symm.trans
    (congrArg (fun tail ↦ leafOps ++ tail) (show raw.drop 6084 = [decoder] by rfl))
#verify_clean partition

theorem source : Materialize.Expands program.gadgets program.witness
    [("dbase", 0), ("abase", 0), ("cbase", 0)] ["surfaceRound"] 0 gadget.body leafOps := by
  have expanded := (Materialize.materialize_sound materialized).2
  rw [partition] at expanded
  exact MaterializeInversion.call_before_op (tail := decoder) expanded (by rfl)
#verify_clean source

theorem ordered : CallLifetimeContract.ordered program.env leafOps = leafOps := by
  rw [CallLifetimeContract.ordered, StableSort.byTime_eq]
  apply List.Pairwise.insertionSort_eq
  have chronological : raw.Pairwise (fun a b ↦ a.startAt.toNs program.env ≤ b.startAt.toNs program.env) := by
    simpa only [schedule, ChronologicalIdentity.witness, IndexedSchedule.select,
      List.map_get_finRange] using schedule.chronological
  exact List.Pairwise.sublist (List.take_sublist _ _) chronological
#verify_clean ordered

sys_keys borrowed := CallLifetimeContract.borrowed program.env leafOps

theorem borrowed_exact : CallLifetimeContract.borrowed program.env leafOps = borrowed := by
  rw [← BorrowedInputAssembly.infer_project, ← BorrowedInputReverse.infer_eq]
  symm
  -- Keep the parsed file out of the per-piece first-use checks; this conversion is checked.
  change borrowed = BorrowedInputReverse.infer
    (leafOps.map (BorrowedInputAssembly.project (fun _ ↦ 0)))
  borrowed_inputs_by_parts

theorem borrowed_data : borrowed.Perm (VerifiedResources.dataInputs 729) := by decide +kernel

theorem plain : PrimitiveSourceAssembly.noCalls gadget.body = true := by rfl

#verify_clean borrowed_exact
#verify_clean borrowed_data
#verify_clean plain
end FormalRV.Examples.GE2021Round.LeafInput
