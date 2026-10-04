import FormalRV.Examples.GE2021Readout.ReadoutFile
import FormalRV.Examples.GE2021Readout.ExtractionMemory
import FormalRV.QParamSpecSys.CallMemory.BorrowedPortCoverage
import FormalRV.QParamSpecSys.CallExecution.PhysicalDataPreservation
import FormalRV.QParamSpecSys.CallLeases.PrimitiveCallMemoryPorts

/-! Exact borrowed inputs of the whole readout, obtained from one saved extraction per data
block. This proof never evaluates the caller's first-use scanner or expands extraction bodies. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutPorts
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem ordered : CallLifetimeContract.ordered Input.program.env ReadoutAssembly.rootOps =
    ReadoutAssembly.rootOps := BorrowedInputAssembly.canonical_order _ _
      (PrimitiveCallMemoryPorts.events ReadoutFile.physical.lifetime)

theorem private_data : ReadoutAssembly.rootOps.all
    (LifetimeSelectionReturn.privateData Input.program.env) = true :=
  PhysicalDataPreservation.run_private ReadoutFile.physical.lifetime
    ReadoutFile.physical.supportedTrace

def representative (i : Nat) := ActiveExtractionSource.roundOps Input.program.witness
  (ReadoutServices.locals i) (ReadoutServices.epoch i) 0

theorem representative_occurs (i : Nat) (legal : i < 3) :
    representative i ⊆ ReadoutAssembly.rootOps := by
  intro op member
  rw [ReadoutExecution.root_operations]
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr legal, ?_⟩
  change op ∈ _ ++ (_ ++ (_ ++ _))
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨0, by decide, member⟩

theorem extraction_input (data ancilla index : Nat) (bound : index < 729) :
    (Reg.data, data + index) ∈ ExtractionMemory.borrowed data ancilla := by
  apply List.mem_map.mpr
  refine ⟨(Reg.data, index), ?_, ?_⟩
  · apply GE2021Round.LeafInput.borrowed_data.mem_iff.mpr
    exact List.mem_map.mpr ⟨index, List.mem_range.mpr bound, rfl⟩
  · change (Reg.data, index + data) = (Reg.data, data + index)
    congr 1
    omega

theorem representative_ports (i index : Nat) (bound : index < 729) :
    (Reg.data, 729 * i + index) ∈ SourceServices.localInputs Input.program.env
      (representative i) := by
  let values := envOf ((("rv_r", 0) :: ReadoutServices.locals i) ++ Input.program.witness)
  change (Reg.data, 729 * i + index) ∈ SourceServices.localInputs
    (envOf Input.program.witness) (ExtractionContract.ops Input.program.witness
      (ActiveExtractionSource.dataExpr.eval values) (ActiveExtractionSource.ancillaExpr.eval values)
      (ActiveExtractionSource.syndromeExpr.eval values) (ReadoutServices.epoch i + 0 * 353800 + 267840))
  rw [ExtractionMemory.ports Input.program.witness]
  have coordinates : ActiveExtractionSource.dataExpr.eval
      (envOf ((("rv_r", 0) :: ReadoutServices.locals i) ++ Input.program.witness)) = 729 * i := by
    change (0 + 0 + 0 % 2 * (0 - 0) + i) * 729 = 729 * i
    omega
  rw [coordinates]
  exact extraction_input _ _ index bound

theorem exact_ports : (SourceServices.localInputs Input.program.env ReadoutAssembly.rootOps).Perm
    (VerifiedResources.dataInputs 2187) := by
  unfold SourceServices.localInputs
  rw [ordered]
  apply BorrowedPortCoverage.ports_of_children ReadoutFile.physical.lifetime
    (of_decide_eq_true (VerifiedResources.dataInputs_unique 2187))
  · intro key member
    obtain ⟨index, range, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp range
    refine ⟨CallLifetimeContract.ordered Input.program.env (representative (index / 729)), ?_, ?_⟩
    · intro op present
      exact representative_occurs _ (by omega)
        ((CallLifetimeContract.ordered_perm _ _).mem_iff.mp present)
    · have port := representative_ports (index / 729) (index % 729) (by omega)
      have split : 729 * (index / 729) + index % 729 = index := by omega
      simpa only [SourceServices.localInputs, split] using port
  · intro key input opened
    obtain ⟨op, member, allocated⟩ := List.mem_flatMap.mp opened
    exact (LifetimeSelectionReturn.private_data 2187 private_data op member key input).2 allocated

#verify_clean ordered
#verify_clean private_data
#verify_clean representative_occurs
#verify_clean extraction_input
#verify_clean representative_ports
#verify_clean exact_ports
end FormalRV.Examples.GE2021Readout.ReadoutPorts
