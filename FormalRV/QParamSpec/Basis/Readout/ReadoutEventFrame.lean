import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.QParamSpec.Hoare.Readout.Readout

/-!
# Record-only readout preserves Born events on disjoint wires

This module proves that the existing record-only readout preserves a Born event on disjoint wires:
one measured record write (`writeCell_band_probability`), the full sweep
(`roChain_band_probability`) and any selection of readings (`roChain_selected_probability`). The
identity holds for arbitrary density matrices and retained record mixtures, with no purity premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisReadoutEventFrame

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParamSpec.BasisReadoutRecordFrame
open FormalRV.QParamSpec.Basis
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)

private theorem band_projected_probability (dim : Nat) (ws : List Nat) (v q : Nat)
    (b : Bool) (hdis : ∀ w ∈ ws, w ≠ q) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (proj q dim b * ρ * (proj q dim b)ᴴ) =
      Matrix.trace (bandProj dim ws (Nat.testBit v) * proj q dim b * ρ) := by
  have hc : bandProj dim ws (Nat.testBit v) * proj q dim b =
      proj q dim b * bandProj dim ws (Nat.testBit v) := by
    rw [bandProj_eq_padBand, padBand_eq_prod]
    apply Commute.list_prod_left
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
    exact pad_u_disjoint_comm' dim p.1 q _ (bool_to_matrix b)
      (hdis p.1 (List.fst_mem_of_mem_zipIdx hp))
  rw [bandReadsProb, proj_conjTranspose]
  calc
    _ = Matrix.trace ((bandProj dim ws (Nat.testBit v) * proj q dim b) * ρ *
        proj q dim b) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (proj q dim b * (bandProj dim ws (Nat.testBit v) * proj q dim b) *
        ρ) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace ((bandProj dim ws (Nat.testBit v) * proj q dim b) * proj q dim b *
        ρ) := by rw [← Matrix.mul_assoc (proj q dim b), ← hc]
    _ = _ := by
      rw [Matrix.mul_assoc (bandProj dim ws (Nat.testBit v)) (proj q dim b) (proj q dim b),
        proj_mul_proj]

/-- One actual measured record-write preserves a selected disjoint band's probability. -/
theorem writeCell_band_probability (dim : Nat) (ws : List Nat) (v q r : Nat)
    (hq : q < dim) (hr : r < dim)
    (hdq : ∀ w ∈ ws, w ≠ q) (hdr : ∀ w ∈ ws, w ≠ r) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (c_eval (writeCell dim q r) ρ) = bandReadsProb dim ws v ρ := by
  have he : c_eval (writeCell dim q r) ρ =
      xConj dim r (proj q dim true * ρ * (proj q dim true)ᴴ) +
        proj q dim false * ρ * (proj q dim false)ᴴ := by
    simp only [writeCell, c_eval, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
    rfl
  have hadd (A B : DensityMat dim) :
      bandReadsProb dim ws v (A + B) =
        bandReadsProb dim ws v A + bandReadsProb dim ws v B := by
    simp only [bandReadsProb, Matrix.mul_add, Matrix.trace_add]
  rw [he, hadd, bandReadsProb_xConj_eq dim ws v r hr hdr,
    band_projected_probability dim ws v q true hdq,
    band_projected_probability dim ws v q false hdq,
    ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add,
    proj_true_add_proj_false q dim hq, Matrix.mul_one]
  rfl

/-- The maintained full record-only sweep preserves that same disjoint-band reading. -/
theorem roChain_band_probability (dim : Nat) (ws : List Nat) (v B cb n : Nat)
    (hB : B + n ≤ dim) (hcb : cb + n ≤ dim)
    (hdB : ∀ i < n, ∀ w ∈ ws, w ≠ B + i)
    (hdcb : ∀ i < n, ∀ w ∈ ws, w ≠ cb + i) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (c_eval (roChain dim B cb n) ρ) = bandReadsProb dim ws v ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bandReadsProb dim ws v
      (c_eval (writeCell dim (B + n) (cb + n)) (c_eval (roChain dim B cb n) ρ)) = _
    rw [writeCell_band_probability dim ws v (B + n) (cb + n) (by omega) (by omega)
      (hdB n (by omega)) (hdcb n (by omega))]
    exact ih (by omega) (by omega) (fun i hi ↦ hdB i (by omega))
      (fun i hi ↦ hdcb i (by omega))

/-- Any selection of those readings is preserved, including the named good-pair event. -/
theorem roChain_selected_probability (dim : Nat) (ws : List Nat) (B cb n : Nat)
    (hB : B + n ≤ dim) (hcb : cb + n ≤ dim)
    (hdB : ∀ i < n, ∀ w ∈ ws, w ≠ B + i)
    (hdcb : ∀ i < n, ∀ w ∈ ws, w ≠ cb + i) (ρ : DensityMat dim)
    (readings : Finset Nat) (P : Nat → Prop) :
    (∑ v ∈ readings, if P v then bandReadsProb dim ws v (c_eval (roChain dim B cb n) ρ)
      else 0) = ∑ v ∈ readings, if P v then bandReadsProb dim ws v ρ else 0 := by
  apply Finset.sum_congr rfl
  intro v _
  rw [roChain_band_probability dim ws v B cb n hB hcb hdB hdcb]

#verify_clean writeCell_band_probability
#verify_clean roChain_band_probability
#verify_clean roChain_selected_probability

end FormalRV.QParamSpec.BasisReadoutEventFrame
