import FormalRV.QParamSpecSys.SourceAssembly.LeafOwnershipAssembly

namespace FormalRV.QParamSpecSys.LeafOwnershipAssemblyTests
open FormalRV.System.SysProg SourceOwnership
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def timing : SysParams := ⟨1,1,1,1,1,1,1,1⟩
private def op : SysOp :=
  {kind := .gate1q 0, startAt := ⟨.lit 0, .ns⟩, qubits := [Site.dataAt (.var "q")]}
private def gadget : SysGadget :=
  {name := "leaf", formals := ["q"], span := ⟨.lit 1, .ns⟩, body := .op op}

def sequential : Block timing [gadget] [] [] [] 0
    (.seq (.call "leaf" [.lit 0] ⟨.lit 0, .ns⟩)
      (.call "leaf" [.lit 0] ⟨.lit 1, .ns⟩)) := by ownership_by_leaf_expansion

def disjoint : Block timing [gadget] [] [] [] 0
    (.seq (.call "leaf" [.lit 0] ⟨.lit 0, .ns⟩)
      (.call "leaf" [.lit 1] ⟨.lit 0, .ns⟩)) := by ownership_by_leaf_expansion

theorem overlap_rejected :
    compatible ⟨0, 1, [(.data, 0)], true⟩ ⟨0, 1, [(.data, 0)], true⟩ = false := by
  decide +kernel

#verify_clean sequential
#verify_clean disjoint
#verify_clean overlap_rejected
end FormalRV.QParamSpecSys.LeafOwnershipAssemblyTests
