import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzFramedRow

/-!
# The spectator-framed Z-readout row through the cell interface

This module consumes the parsed spectator-framed Z-readout row of `HoareMzFramedRow` through the shared cell
interface: the source row at a row context (`blockAt`), its cell reading at a readout call (`source_cells`),
and the command's avoidance of wires outside its footprint (`command_avoids`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareMzCells

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareReadoutContracts HoareAdderReadoutChain
open ResourceProof (gDefs)
open MzOutcomes (mzChain)

/-- The parsed spectator-framed row at a row context, read from `HoareMzFramedRow.blockAt`. -/
theorem blockAt (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) :
    BlockAt SemanticProof.gMzDescendingReq gDefs F c (v "dim")
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  rw [← HoareMzFramedRow.row_is_parsed]
  exact HoareMzFramedRow.blockAt gDefs F c v hc.values hg x hx

theorem source_cells (F dim off n cb a : Nat) (c : Ctx)
    (hsep : off + 3 * n ≤ cb) (hfit : cb + n ≤ dim) :
    SProp'.holds gDefs F (readoutContext c dim off n cb a)
      SemanticProof.gMzDescendingReq.requires ∧
    CellStep dim (mzChain dim off 3 cb n)
      (zeroBandCells cb n ++ readCells off n a) (readCells off n 0) := by
  let v := readoutValues dim off n cb
  let cc := readoutContext c dim off n cb a
  have hc : RowCtx v cc := by
    refine ⟨?_, rfl⟩
    intro s hs
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [cc, v, readoutContext, readoutValues, Ctx.lookupVar]
  have hg : Geometry v := by
    refine ⟨by change 0 < 3; decide, ?_, hfit, ?_⟩
    · intro k hk; change k < n at hk; change off + 3 * k < dim; omega
    · intro i j hi hj; change i < n at hi; change off + 3 * i ≠ cb + j; omega
  refine ⟨requires_of_geometry F v cc hc hg, ?_⟩
  have hin : ∀ p ∈ zeroBandCells cb n ++ readCells off n a, p.1 < dim := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      dsimp only
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      have hk := List.mem_range.mp hk
      dsimp only
      omega
  exact HoareMzFramedRow.row_frame gDefs F cc v hc.values hg _
    (HoareMzFramedRow.block gDefs F cc v hc.values) a _ _ hin (fun p hp ↦ hp)
    (fun p hp ↦ Or.inl (List.mem_append_left _ hp))

theorem command_avoids {dim : Nat} (q base stride cb W : Nat)
    (h : ∀ k < W, q ≠ base + stride * k ∧ q ≠ cb + k) :
    ComAvoids q (mzChain dim base stride cb W) := by
  induction W with
  | zero => exact .cskip
  | succ W ih =>
    have hk := h W (Nat.lt_succ_self W)
    exact .useq (ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)))
      (.useq (ComAvoids.writeCell q _ _ hk.1 hk.2)
        (ComAvoids.writeCell q _ _ hk.2 hk.1))

#verify_clean blockAt
#verify_clean source_cells
#verify_clean command_avoids

end FormalRV.Audit.Gidney2025.HoareMzCells
