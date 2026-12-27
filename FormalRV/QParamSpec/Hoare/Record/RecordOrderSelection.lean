import FormalRV.QParamSpec.Hoare.Record.RecordPackedSequence
import Mathlib.Data.List.Nodup
import FormalRV.QParamSpec.Hoare.Record.RecordChannelFrame

/-!
# Record selection under reordering of saved records

This module proves that reordering saved records preserves selection when the readings name the same
physical bits. `cellsProj_perm`, `bandProj_perm` and `selected_perm` handle permuted bands;
`reorderReading` with `branch_reorder` and `reorderReading_inverse` reindexes branches, and
`readingEquiv` and `classical_perm` transport classicality.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordOrderSelection

open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_cons)

theorem cellsProj_perm (dim : Nat) {xs ys : List (Nat × Bool)} (h : xs.Perm ys) :
    cellsProj dim xs = cellsProj dim ys := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [cellsProj_cons, cellsProj_cons, ih]
  | swap x y xs =>
    simp only [cellsProj_cons, ← mul_assoc]
    rw [proj_comm_proj]
  | trans h h' ih ih' => exact ih.trans ih'

theorem band_cells_physical (dim : Nat) (ws : List Nat) (reading physical : Nat → Bool)
    (h : ∀ p ∈ ws.zipIdx, reading p.2 = physical p.1) :
    bandProj dim ws reading = cellsProj dim (ws.map (fun q ↦ (q, physical q))) := by
  rw [RecordChannelFrame.band_cells]
  have he : ws.zipIdx.map (fun p ↦ (p.1, reading p.2)) =
      ws.zipIdx.map (fun p ↦ (p.1, physical p.1)) := by
    apply List.map_congr_left
    intro p hp
    rw [h p hp]
  rw [he]
  congr 1
  calc
    _ = (ws.zipIdx.map Prod.fst).map (fun q ↦ (q, physical q)) := by
      rw [List.map_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]

/-- The order may change; each reading bit must still designate the same physical wire. -/
theorem bandProj_perm (dim : Nat) (ws vs : List Nat) (a b physical : Nat → Bool)
    (hp : ws.Perm vs)
    (ha : ∀ p ∈ ws.zipIdx, a p.2 = physical p.1)
    (hb : ∀ p ∈ vs.zipIdx, b p.2 = physical p.1) :
    bandProj dim ws a = bandProj dim vs b := by
  rw [band_cells_physical dim ws a physical ha, band_cells_physical dim vs b physical hb]
  exact cellsProj_perm dim (hp.map _)

theorem selected_perm (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (left right : Band × SExpr) (physical : Nat → Bool)
    (hp : (left.1.wires de F c).Perm (right.1.wires de F c))
    (hl : ∀ p ∈ (left.1.wires de F c).zipIdx,
      (toN (SExpr.evalF de F c left.2)).testBit p.2 = physical p.1)
    (hr : ∀ p ∈ (right.1.wires de F c).zipIdx,
      (toN (SExpr.evalF de F c right.2)).testBit p.2 = physical p.1)
    (rho : DensityMat dim) :
    selectedRecord de F c dim left rho = selectedRecord de F c dim right rho := by
  unfold selectedRecord
  rw [bandProj_perm dim _ _ _ _ physical hp hl hr]

#verify_clean cellsProj_perm
#verify_clean band_cells_physical
#verify_clean bandProj_perm
#verify_clean selected_perm

open FormalRV.QParamSpec.BasisRail (bitWord bitWord_lt testBit_bitWord)
open scoped BigOperators

/-- Pack the same physical reading in the requested wire order. -/
def reorderReading (ws vs : List Nat) (m : Nat) : Nat :=
  bitWord (fun k ↦ m.testBit (vs.idxOf (ws[k]?.getD 0))) ws.length

theorem reorderReading_lt (ws vs : List Nat) (m : Nat) :
    reorderReading ws vs m < 2 ^ ws.length := bitWord_lt _ _

theorem reorderReading_bit (ws vs : List Nat) (m : Nat) (p : Nat × Nat)
    (hp : p ∈ ws.zipIdx) :
    (reorderReading ws vs m).testBit p.2 = m.testBit (vs.idxOf p.1) := by
  have hk : p.2 < ws.length := by simpa using! List.snd_lt_of_mem_zipIdx hp
  rw [reorderReading, testBit_bitWord _ _ _ hk, List.mem_zipIdx_iff_getElem?.mp hp]
  rfl

/-- The existing permutation rule selects the identical physical branch in either order. -/
theorem branch_reorder (dim : Nat) (ws vs : List Nat) (m : Nat)
    (hp : ws.Perm vs) (hd : vs.Nodup) (rho : DensityMat dim) :
    RecordPackedSequence.branch dim ws (reorderReading ws vs m) rho =
      RecordPackedSequence.branch dim vs m rho := by
  have he : bandProj dim ws (reorderReading ws vs m).testBit =
      bandProj dim vs m.testBit := by
    apply bandProj_perm dim ws vs _ _ (fun q ↦ m.testBit (vs.idxOf q)) hp
    · exact reorderReading_bit ws vs m
    · intro p hm
      obtain ⟨hi, he⟩ := List.mem_zipIdx' hm
      rw [he, hd.idxOf_getElem p.2 hi]
  unfold RecordPackedSequence.branch
  rw [he]

theorem reorderReading_inverse (ws vs : List Nat) (m : Nat)
    (hp : ws.Perm vs) (hd : vs.Nodup) (hm : m < 2 ^ vs.length) :
    reorderReading vs ws (reorderReading ws vs m) = m := by
  apply (bitWord_eq_iff _ _ _ hm).mpr
  intro k hk
  simp only [List.getElem?_eq_getElem hk, Option.getD_some]
  have hq : vs[k] ∈ ws := hp.mem_iff.mpr (List.getElem_mem hk)
  have hi := List.idxOf_lt_length_iff.mpr hq
  rw [reorderReading, testBit_bitWord _ _ _ hi, List.getElem?_idxOf hq]
  simp only [Option.getD_some, hd.idxOf_getElem k hk]

/-- Reindexing does not omit or duplicate a measurement outcome. -/
def readingEquiv (ws vs : List Nat) (hp : ws.Perm vs) (hd : vs.Nodup) :
    Fin (2 ^ ws.length) ≃ Fin (2 ^ vs.length) where
  toFun m := ⟨reorderReading vs ws m.val, reorderReading_lt vs ws m.val⟩
  invFun m := ⟨reorderReading ws vs m.val, reorderReading_lt ws vs m.val⟩
  left_inv m := Fin.ext (reorderReading_inverse vs ws m.val hp.symm
    (hp.nodup_iff.mpr hd) m.isLt)
  right_inv m := Fin.ext (reorderReading_inverse ws vs m.val hp hd m.isLt)

theorem classical_perm (dim : Nat) (ws vs : List Nat) (hp : ws.Perm vs)
    (hd : vs.Nodup) (rho : DensityMat dim) (hc : ClassicalOnWires dim ws rho) :
    ClassicalOnWires dim vs rho := by
  change rho = ∑ m : Fin (2 ^ vs.length), RecordPackedSequence.branch dim vs m.val rho
  calc
    rho = ∑ m : Fin (2 ^ ws.length), RecordPackedSequence.branch dim ws m.val rho := hc
    _ = ∑ m : Fin (2 ^ ws.length),
        RecordPackedSequence.branch dim vs ((readingEquiv ws vs hp hd) m).val rho := by
      apply Finset.sum_congr rfl
      intro m _
      exact (branch_reorder dim vs ws m.val hp.symm (hp.nodup_iff.mpr hd) rho).symm
    _ = _ := Equiv.sum_comp (readingEquiv ws vs hp hd)
      (fun m ↦ RecordPackedSequence.branch dim vs m.val rho)

#verify_clean reorderReading_lt
#verify_clean reorderReading_bit
#verify_clean branch_reorder
#verify_clean reorderReading_inverse
#verify_clean readingEquiv
#verify_clean classical_perm

end FormalRV.QParamSpec.Hoare.RecordOrderSelection
