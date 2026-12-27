import FormalRV.QParamSpec.Hoare.Record.RecordChannelFrame
import FormalRV.QParamSpec.Hoare.Record.RecordJointSelection

/-!
# Packed readings select ordered band readings

This module proves that one packed reading selects exactly the corresponding ordered band readings.
`band_append`, `band_append_reading` and `select_append` split an appended band, `band_reading_mod` and
`selected_split` split the reading, and `classical_append` and `classical_flatten` transport
classicality across appended and flattened bands.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPackedSelection

open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_append)
open RecordChannelFrame (band_cells)
open RecordJointSelection (projectors_commute)
open scoped BigOperators Classical

theorem band_append (dim : Nat) (ws vs : List Nat) (bits : Nat → Bool) :
    bandProj dim (ws ++ vs) bits =
      bandProj dim ws bits * bandProj dim vs (fun k ↦ bits (ws.length + k)) := by
  simp only [band_cells, List.zipIdx_append, Nat.zero_add, List.map_append, cellsProj_append]
  congr 1
  rw [List.zipIdx_eq_map_add]
  simp only [List.map_map, Function.comp_def]

theorem band_append_reading (dim : Nat) (ws vs : List Nat) (reading : Nat) :
    bandProj dim (ws ++ vs) reading.testBit =
      bandProj dim ws reading.testBit * bandProj dim vs (reading / 2 ^ ws.length).testBit := by
  rw [band_append]
  congr 2
  funext k
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

theorem select_append (dim : Nat) (ws vs : List Nat) (reading : Nat)
    (hw : ∀ w ∈ ws, w < dim) (hv : ∀ w ∈ vs, w < dim) (rho : DensityMat dim) :
    bandProj dim (ws ++ vs) reading.testBit * rho *
        (bandProj dim (ws ++ vs) reading.testBit)ᴴ =
      bandProj dim vs (reading / 2 ^ ws.length).testBit *
        (bandProj dim ws reading.testBit * rho * (bandProj dim ws reading.testBit)ᴴ) *
          (bandProj dim vs (reading / 2 ^ ws.length).testBit)ᴴ := by
  rw [band_append_reading,
    (projectors_commute dim ws vs _ _ hw hv).eq]
  simp only [conjTranspose_mul, mul_assoc]

theorem band_range_map_pattern (n : Nat) (wire : Nat → Nat) (f bits : Nat → Bool) :
    (∀ p ∈ ((List.range n).map wire).zipIdx, f p.1 = bits p.2) ↔
      ∀ k < n, f (wire k) = bits k := by
  constructor
  · intro h k hk
    apply h (wire k, k)
    rw [List.mk_mem_zipIdx_iff_getElem?]
    simp [List.getElem?_map, List.getElem?_range hk]
  · intro h p hp
    have hk : p.2 < n := by simpa using! List.snd_lt_of_mem_zipIdx hp
    have he := List.fst_eq_of_mem_zipIdx hp
    simp only [Nat.sub_zero, List.getElem_map, List.getElem_range] at he
    rw [he]
    exact h _ hk

theorem band_reading_mod (dim : Nat) (ws : List Nat) (reading : Nat) :
    bandProj dim ws (reading % 2 ^ ws.length).testBit =
      bandProj dim ws reading.testBit := by
  rw [band_cells, band_cells]
  apply congrArg (cellsProj dim)
  apply List.map_congr_left
  intro p hp
  have hi : p.2 < ws.length := by simpa using! List.snd_lt_of_mem_zipIdx hp
  simp [Nat.testBit_mod_two_pow, hi]

theorem selected_split (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (whole first second : Band × SExpr)
    (hwires : whole.1.wires de F c = first.1.wires de F c ++ second.1.wires de F c)
    (hfirst : toN (SExpr.evalF de F c first.2) =
      toN (SExpr.evalF de F c whole.2) % 2 ^ (first.1.wires de F c).length)
    (hsecond : toN (SExpr.evalF de F c second.2) =
      toN (SExpr.evalF de F c whole.2) / 2 ^ (first.1.wires de F c).length)
    (hw : ∀ w ∈ first.1.wires de F c, w < dim)
    (hv : ∀ w ∈ second.1.wires de F c, w < dim) (rho : DensityMat dim) :
    selectedRecord de F c dim whole rho =
      selectedRecord de F c dim second (selectedRecord de F c dim first rho) := by
  unfold selectedRecord
  simp only [hwires, hfirst, hsecond, band_reading_mod]
  exact select_append dim _ _ _ hw hv rho

theorem classical_append (dim : Nat) (ws vs : List Nat)
    (hw : ∀ w ∈ ws, w < dim) (hv : ∀ w ∈ vs, w < dim)
    (rho : DensityMat dim) (hws : ClassicalOnWires dim ws rho)
    (hvs : ClassicalOnWires dim vs rho) : ClassicalOnWires dim (ws ++ vs) rho := by
  let e : Fin (2 ^ vs.length) × Fin (2 ^ ws.length) ≃ Fin (2 ^ (ws ++ vs).length) :=
    finProdFinEquiv.trans (finCongr (by simp [pow_add, Nat.mul_comm]))
  let f (k : Fin (2 ^ (ws ++ vs).length)) :=
    bandProj dim (ws ++ vs) k.val.testBit * rho *
      (bandProj dim (ws ++ vs) k.val.testBit)ᴴ
  change rho = ∑ k, f k
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_comm]
  rw [RecordJointSelection.joint_reconstruction dim ws vs hw hv rho hws hvs]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only [f, e, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change _ = bandProj dim (ws ++ vs) (m.val + 2 ^ ws.length * n.val).testBit * rho *
    (bandProj dim (ws ++ vs) (m.val + 2 ^ ws.length * n.val).testBit)ᴴ
  rw [select_append dim ws vs _ hw hv]
  have hmod : (m.val + 2 ^ ws.length * n.val) % 2 ^ ws.length = m.val := by
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
  have hdiv : (m.val + 2 ^ ws.length * n.val) / 2 ^ ws.length = n.val := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt m.isLt]
    exact Nat.zero_add _
  rw [hdiv, ← band_reading_mod dim ws (m.val + 2 ^ ws.length * n.val), hmod]

theorem classical_flatten (dim : Nat) (bands : List (List Nat))
    (hw : ∀ ws ∈ bands, ∀ w ∈ ws, w < dim) (rho : DensityMat dim)
    (hr : ∀ ws ∈ bands, ClassicalOnWires dim ws rho) :
    ClassicalOnWires dim bands.flatten rho := by
  induction bands with
  | nil => simp [ClassicalOnWires, bandProj]
  | cons ws rest ih =>
    simp only [List.flatten_cons]
    apply classical_append dim ws rest.flatten (hw ws List.mem_cons_self)
    · intro w h
      obtain ⟨vs, hvs, hmem⟩ := List.mem_flatten.mp h
      exact hw vs (List.mem_cons_of_mem _ hvs) w hmem
    · exact hr ws List.mem_cons_self
    · exact ih (fun vs h ↦ hw vs (List.mem_cons_of_mem _ h))
        (fun vs h ↦ hr vs (List.mem_cons_of_mem _ h))

#verify_clean classical_flatten
#verify_clean classical_append
#verify_clean band_append
#verify_clean band_append_reading
#verify_clean select_append
#verify_clean band_range_map_pattern
#verify_clean band_reading_mod
#verify_clean selected_split

end FormalRV.QParamSpec.Hoare.RecordPackedSelection
