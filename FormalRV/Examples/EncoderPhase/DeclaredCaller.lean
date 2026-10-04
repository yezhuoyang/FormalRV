import FormalRV.Examples.EncoderPhase.CompleteCaller
import FormalRV.Compile.System.Physical.SystemPhysicalBinding

/-! The real call's declared registers determine its chart. These checks distinguish identity
capacity from live hardware capacity and exercise offsets, bounds and namespace separation. -/
namespace FormalRV.Examples.EncoderPhase.DeclaredCaller

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemPhysicalArena PreparationExecution BorrowedCaller PhysicalExecution
open scoped Kronecker

def space := ofTotals env (program.totals.get (by decide +kernel))

def placement := (certify space block).get (by decide +kernel)

theorem declarations : space.ancillas = 3 ∧ space.data = 2 ∧ space.width = 5 := by
  decide +kernel

theorem distinct_namespaces :
    space.address (.anc, 0) = some ⟨0, by decide +kernel⟩ ∧
    space.address (.data, 0) = some ⟨3, by decide +kernel⟩ ∧
    space.address (.anc, 3) = none ∧ space.address (.data, 2) = none ∧
    space.address (.patch, 0) = none ∧ space.address (.syn, 0) = none := by
  decide +kernel

theorem all_operations_read :
    ∀ op ∈ ops, (SystemPhysicalInstrument.read env block op).isSome = true := by
  decide +kernel

/-- Actual thirteen-operation operands use the generated address chart, without a supplied map. -/
theorem actual_operand (op : SysOp) (member : op ∈ ops) :
    let count := match op.kind with
      | .requestAncilla count | .releaseAncilla count => count.eval env
      | _ => 1
    ∃ qs, (Lifetimes.keysOf env count op.qubits).mapM (SystemEncoder.wire block) = some qs ∧
      (Lifetimes.keysOf env count op.qubits).mapM space.address =
        some (qs.map placement.ports) := by
  have accepted := all_operations_read op member
  exact SystemPhysicalBinding.read_addresses placement env op
    ((SystemPhysicalInstrument.read env block op).get accepted) (Option.some_get accepted).symm

theorem declared_caller (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :
    (SystemChannelFrameLayout.atLayout localChannel placement.chart.index.symm).run ρ =
      (partialTrace (ρ.submatrix placement.chart.index placement.chart.index) ⊗ₖ
        LivePreparation.density).submatrix placement.chart.index.symm placement.chart.index.symm :=
  SystemPhysicalBinding.framed_contract placement localChannel LivePreparation.density
    local_contract ρ

def offsetSpace : Space := ⟨5, 4⟩
def ancBlock : SystemEncoder.Block 1 := ⟨.anc, 2⟩
def dataBlock : SystemEncoder.Block 1 := ⟨.data, 1⟩
def ancPlacement := (certify offsetSpace ancBlock).get (by decide +kernel)
def dataPlacement := (certify offsetSpace dataBlock).get (by decide +kernel)

theorem offsets :
    (List.finRange 3).map (fun q ↦ (ancPlacement.ports q).val) = [2, 3, 4] ∧
    (List.finRange 3).map (fun q ↦ (dataPlacement.ports q).val) = [6, 7, 8] := by
  decide +kernel

theorem reject_crossing_boundaries :
    (certify offsetSpace (show SystemEncoder.Block 1 from ⟨.anc, 3⟩)).isSome = false ∧
    (certify offsetSpace (show SystemEncoder.Block 1 from ⟨.data, 2⟩)).isSome = false ∧
    (certify offsetSpace (show SystemEncoder.Block 1 from ⟨.patch, 0⟩)).isSome = false ∧
    (certify offsetSpace (show SystemEncoder.Block 1 from ⟨.syn, 0⟩)).isSome = false := by
  decide +kernel

/-- Checking declared bounds does not enumerate basis states or wire permutations. -/
theorem large_identity_space :
    (certify (⟨100000, 100000⟩ : Space)
      (show SystemEncoder.Block 998 from ⟨.anc, 99000⟩)).isSome = true ∧
    (certify (⟨100000, 100000⟩ : Space)
      (show SystemEncoder.Block 998 from ⟨.data, 99001⟩)).isSome = false := by
  decide +kernel

#verify_clean declarations
#verify_clean distinct_namespaces
#verify_clean all_operations_read
#verify_clean actual_operand
#verify_clean declared_caller
#verify_clean offsets
#verify_clean reject_crossing_boundaries
#verify_clean large_identity_space

end FormalRV.Examples.EncoderPhase.DeclaredCaller
