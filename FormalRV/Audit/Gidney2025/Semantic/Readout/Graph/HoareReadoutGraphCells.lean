import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic

/-!
# Reset cells of arithmetic callers from the coherent readout row

This module lets arithmetic callers recover their reset cells by consuming the coherent source row:
`cells_of_rows` takes the authored row as a premise, with no implementation shortcut, and gives the cell
step from a clean record band and data word `x` to a zero data word, and `absolute_cells` shows that the
actual row implementation `mxChain` supplies the reset used by the basis callers.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareReadoutContracts (Geometry dataCells mxChain)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphSemantic (absoluteContext absoluteValues absolute_values)

theorem absolute_geometry (v : String → Nat) (hg : Geometry v) :
    Geometry (absoluteValues v) :=
  ⟨hg.stride_pos, hg.data_fit, hg.record_fit, hg.separated⟩

/-- This consumer accepts the authored row as a premise, with no implementation shortcut. -/
theorem cells_of_rows (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (x : Nat) : CellStep (v "dim") C
      (zeroBandCells (v "cb") (v "W") ++ dataCells v x) (dataCells v 0) := by
  have hfit : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x,
      p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have := hg.record_fit
      omega
    · exact ReadoutGraphSupport.data_fit v hg x p hp
  intro rho hin
  exact ReadoutGraphSupport.reset_support F c v hc hr hg ht C rows rho
    (satCells_of_sub _ _ _ hfit (fun p hp ↦ List.mem_append_left _ hp) rho hin)

theorem absolute_guard (F : Nat) (c : Ctx) (v : String → Nat) (hg : Geometry v) :
    SProp'.holds defs F (absoluteContext c v) row.requires :=
  ReadoutGraphChannel.requires_of_geometry F _ (absoluteValues v) (absolute_values c v)
    (absolute_geometry v hg) (Nat.zero_le _)

/-- The actual row implementation supplies the reset used by old basis callers. -/
theorem absolute_cells (F : Nat) (c : Ctx) (v : String → Nat) (hg : Geometry v)
    (x : Nat) : CellStep (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (zeroBandCells (v "cb") (v "W") ++ dataCells v x) (dataCells v 0) := by
  have rows := ReadoutGraphSemantic.state_rows F (absoluteContext c v) (absoluteValues v)
    (absolute_values c v) rfl
  exact cells_of_rows F _ (absoluteValues v) (absolute_values c v) rfl
    (absolute_geometry v hg) (Nat.zero_le _) _ rows x

#verify_clean absolute_geometry
#verify_clean cells_of_rows
#verify_clean absolute_guard
#verify_clean absolute_cells

end ReadoutGraphCells

end FormalRV.Audit.Gidney2025
