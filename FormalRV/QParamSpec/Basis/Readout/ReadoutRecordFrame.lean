import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamSpec.Basis.RecordMixture
import FormalRV.Verifier.ProofGate

/-!
# Data-band Born reads ignore the release-record mixture

This module proves that the existing Born read of a selected data band ignores the existing
release-record mixture on disjoint wires: a physical X on a disjoint record wire leaves the read
unchanged (`bandReadsProb_xConj_eq`), so does every record-mask branch (`bandReadsProb_flipBy_eq`),
and the normalized release mixture has the core's selected data-band probability
(`bandReadsProb_normalized_mix_eq`, `selected_band_normalized_mix_eq`). No alternative event,
density, or forgetting semantics is introduced.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisReadoutRecordFrame

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Basis

private theorem bandProj_comm_x (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool)
    (w : Nat) (hdis : ∀ q ∈ ws, q ≠ w) :
    bandProj dim ws bitAt * pad_u dim w σx =
      pad_u dim w σx * bandProj dim ws bitAt := by
  rw [bandProj_eq_padBand, padBand_eq_prod]
  apply Commute.list_prod_left
  intro A hA
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  exact pad_u_disjoint_comm' dim p.1 w _ σx
    (hdis p.1 (List.fst_mem_of_mem_zipIdx hp))

/-- A physical X on a disjoint record wire leaves the selected data-band Born read unchanged. -/
theorem bandReadsProb_xConj_eq (dim : Nat) (ws : List Nat) (v w : Nat)
    (hw : w < dim) (hdis : ∀ q ∈ ws, q ≠ w) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (xConj dim w ρ) = bandReadsProb dim ws v ρ := by
  have hc := bandProj_comm_x dim ws (Nat.testBit v) w hdis
  unfold bandReadsProb xConj
  calc
    _ = Matrix.trace ((bandProj dim ws (Nat.testBit v) * pad_u dim w σx) *
        ρ * pad_u dim w σx) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((pad_u dim w σx * bandProj dim ws (Nat.testBit v)) *
        ρ * pad_u dim w σx) := by rw [hc]
    _ = Matrix.trace (pad_u dim w σx * (bandProj dim ws (Nat.testBit v) * ρ) *
        pad_u dim w σx) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (pad_u dim w σx * pad_u dim w σx *
        (bandProj dim ws (Nat.testBit v) * ρ)) := Matrix.trace_mul_cycle _ _ _
    _ = _ := by
      rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hw, Matrix.one_mul]

/-- Every branch of the existing record-mask mixture has the same selected data reading. -/
theorem bandReadsProb_flipBy_eq (dim : Nat) (ws : List Nat) (v : Nat)
    (mask : List Nat) (hmask : ∀ w ∈ mask, w < dim)
    (hdis : ∀ w ∈ mask, ∀ q ∈ ws, q ≠ w) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (flipBy dim mask ρ) = bandReadsProb dim ws v ρ := by
  induction mask with
  | nil => rfl
  | cons w mask ih =>
    rw [flipBy_cons, bandReadsProb_xConj_eq dim ws v w
      (hmask w (List.mem_cons_self)) (hdis w (List.mem_cons_self))]
    exact ih (fun q hq ↦ hmask q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hdis q (List.mem_cons_of_mem _ hq))

private theorem bandReadsProb_mix (dim : Nat) (ws : List Nat) (v : Nat)
    (records : List Nat) (hr : ∀ w ∈ records, w < dim)
    (hdis : ∀ w ∈ records, ∀ q ∈ ws, q ≠ w) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (mix dim records ρ) =
      (2 : ℂ) ^ records.length * bandReadsProb dim ws v ρ := by
  induction records with
  | nil => simp only [mix_nil, List.length_nil, pow_zero, one_mul]
  | cons w records ih =>
    rw [mix_cons]
    have hadd (A B : DensityMat dim) :
        bandReadsProb dim ws v (A + B) =
          bandReadsProb dim ws v A + bandReadsProb dim ws v B := by
      simp only [bandReadsProb, Matrix.mul_add, Matrix.trace_add]
    rw [hadd, bandReadsProb_xConj_eq dim ws v w (hr w (List.mem_cons_self))
      (hdis w (List.mem_cons_self)),
      ih (fun q hq ↦ hr q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hdis q (List.mem_cons_of_mem _ hq)), List.length_cons, pow_succ]
    ring

/-- The normalized release mixture has exactly the core's selected data-band probability. -/
theorem bandReadsProb_normalized_mix_eq (dim : Nat) (ws : List Nat) (v : Nat)
    (records : List Nat) (hr : ∀ w ∈ records, w < dim)
    (hdis : ∀ w ∈ records, ∀ q ∈ ws, q ≠ w) (ρ : DensityMat dim) :
    bandReadsProb dim ws v ((1 / 2 : ℂ) ^ records.length • mix dim records ρ) =
      bandReadsProb dim ws v ρ := by
  have hsmul (a : ℂ) (A : DensityMat dim) :
      bandReadsProb dim ws v (a • A) = a * bandReadsProb dim ws v A := by
    simp only [bandReadsProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hsmul, bandReadsProb_mix dim ws v records hr hdis, ← mul_assoc, ← mul_pow]
  norm_num

/-- Selecting the same subset of data readings preserves this equality. In particular, the
selection may be the nonzero good-pair event after its parsed subband identity is proved. -/
theorem selected_band_normalized_mix_eq (dim : Nat) (ws : List Nat) (readings : Finset Nat)
    (P : Nat → Prop) (records : List Nat) (hr : ∀ w ∈ records, w < dim)
    (hdis : ∀ w ∈ records, ∀ q ∈ ws, q ≠ w) (ρ : DensityMat dim) :
    (∑ v ∈ readings, if P v then bandReadsProb dim ws v
      ((1 / 2 : ℂ) ^ records.length • mix dim records ρ) else 0) =
      ∑ v ∈ readings, if P v then bandReadsProb dim ws v ρ else 0 := by
  apply Finset.sum_congr rfl
  intro v _
  rw [bandReadsProb_normalized_mix_eq dim ws v records hr hdis]

#verify_clean bandReadsProb_xConj_eq
#verify_clean bandReadsProb_flipBy_eq
#verify_clean bandReadsProb_normalized_mix_eq
#verify_clean selected_band_normalized_mix_eq

end FormalRV.QParamSpec.BasisReadoutRecordFrame
