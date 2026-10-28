import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrepFramed
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.Core.UComUnitary
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohBranch

/-!
# Gradient frame of the top-level row

This module defines the gradient frame `gU` of the top-level row: a band of Hadamards on the rail-1
wires `A + 1 + 3 i` (`i < M`) followed by the gradient phases on the same wires. It is a fixed unitary
(`gU_unitary`) touching only those wires, so it commutes with every pad, band projector, key branch and
reset chain on other wires (`gU_padComm`, `gU_bandProj`, `gU_keyBranch`, `gU_forget`), and it sends a
basis label whose band is clear to the uniform gradient superposition over that band (`gU_vec`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.Hoare (PadComm forgetRest_conj_comm)
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest bandProj)
open FormalRV.QParamSpec.BasisPhaseBand (rzMat rzMat_zero rzMat_succ rzMat_on_basis rzPhase
  gradAngle gradPhase_eq)
open FormalRV.QParam.Ex1W (bandMatW bandMatW_zero bandMatW_succ bandOverW bandOverW_at
  bandMatW_on_band_zero sqrt2_half_pow uc_eval_H_eq_padW)
open SemanticProof (gpWire)

/-- the gradient frame: Hadamards then the gradient phases on the rail-1 wires A+1+3i, i<M -/
noncomputable def gU (dim A M : Nat) : Square dim :=
  rzMat dim (gpWire A) (gradAngle M) M * bandMatW dim (ScatterBandFramed.wire A) M

/-! ### Unitarity -/

theorem gU_uc_eval_Rz (dim q : Nat) (θ : ℝ) :
    uc_eval (BaseUCom.Rz θ q : BaseUCom dim) = pad_u dim q (rotation 0 0 θ) := rfl

theorem gU_unitary_mul {dim : Nat} {U V : Square dim} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    hV]

theorem gU_bandMatW_unitary (dim : Nat) (wire : Nat → Nat) :
    ∀ n, (∀ i, i < n → wire i < dim) → (bandMatW dim wire n)ᴴ * bandMatW dim wire n = 1
  | 0, _ => by rw [bandMatW_zero, Matrix.conjTranspose_one, Matrix.one_mul]
  | n + 1, h => by
      rw [bandMatW_succ]
      refine gU_unitary_mul ?_ (gU_bandMatW_unitary dim wire n (fun i hi ↦ h i (by omega)))
      rw [← uc_eval_H_eq_padW]
      exact uc_eval_unitary_of_wellTyped _ (UCom.WellTyped.app1 (h n (by omega)))

theorem gU_rzMat_unitary (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) :
    ∀ n, (∀ i, i < n → wire i < dim) → (rzMat dim wire θ n)ᴴ * rzMat dim wire θ n = 1
  | 0, _ => by rw [rzMat_zero, Matrix.conjTranspose_one, Matrix.one_mul]
  | n + 1, h => by
      rw [rzMat_succ]
      exact gU_unitary_mul (uc_eval_unitary_of_wellTyped _ (UCom.WellTyped.app1 (h n (by omega))))
        (gU_rzMat_unitary dim wire θ n (fun i hi ↦ h i (by omega)))

theorem gU_unitary (dim A M : Nat) (hfit : ∀ i, i < M → A + 1 + 3 * i < dim) :
    (gU dim A M)ᴴ * gU dim A M = 1 ∧ gU dim A M * (gU dim A M)ᴴ = 1 := by
  have h : (gU dim A M)ᴴ * gU dim A M = 1 :=
    gU_unitary_mul (gU_rzMat_unitary dim (gpWire A) (gradAngle M) M hfit)
      (gU_bandMatW_unitary dim (ScatterBandFramed.wire A) M hfit)
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-! ### Commuting with operators that commute with every pad on the band -/

theorem gU_bandMatW_comm (dim : Nat) (wire : Nat → Nat) (P : Square dim) :
    ∀ n, (∀ i, i < n → PadComm dim (wire i) P) →
      P * bandMatW dim wire n = bandMatW dim wire n * P
  | 0, _ => by rw [bandMatW_zero, Matrix.one_mul, Matrix.mul_one]
  | n + 1, h => by
      rw [bandMatW_succ, ← Matrix.mul_assoc, h n (by omega) hMatrix, Matrix.mul_assoc,
        gU_bandMatW_comm dim wire P n (fun i hi ↦ h i (by omega)), Matrix.mul_assoc]

theorem gU_rzMat_comm (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (P : Square dim) :
    ∀ n, (∀ i, i < n → PadComm dim (wire i) P) →
      P * rzMat dim wire θ n = rzMat dim wire θ n * P
  | 0, _ => by rw [rzMat_zero, Matrix.one_mul, Matrix.mul_one]
  | n + 1, h => by
      rw [rzMat_succ, gU_uc_eval_Rz, ← Matrix.mul_assoc, h n (by omega), Matrix.mul_assoc,
        gU_rzMat_comm dim wire θ P n (fun i hi ↦ h i (by omega)), Matrix.mul_assoc]

theorem gU_comm (dim A M : Nat) (P : Square dim)
    (hP : ∀ i, i < M → PadComm dim (A + 1 + 3 * i) P) :
    P * gU dim A M = gU dim A M * P := by
  rw [gU, ← Matrix.mul_assoc, gU_rzMat_comm dim (gpWire A) (gradAngle M) P M hP,
    Matrix.mul_assoc, gU_bandMatW_comm dim (ScatterBandFramed.wire A) P M hP, Matrix.mul_assoc]

theorem gU_comm' (dim A M : Nat) (P : Square dim)
    (hP : ∀ i, i < M → PadComm dim (A + 1 + 3 * i) P) :
    P * (gU dim A M)ᴴ = (gU dim A M)ᴴ * P := by
  have h := congrArg Matrix.conjTranspose
    (gU_comm dim A M Pᴴ (fun i hi ↦ (hP i hi).conjTranspose))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h
  exact h.symm

theorem gU_padComm (dim A M w : Nat) (hw : ∀ i, i < M → A + 1 + 3 * i ≠ w) :
    PadComm dim w (gU dim A M) := fun N ↦
  (gU_comm dim A M (pad_u dim w N) (fun i hi ↦ PadComm.of_pad (hw i hi).symm N)).symm

theorem gU_padComm' (dim A M w : Nat) (hw : ∀ i, i < M → A + 1 + 3 * i ≠ w) :
    PadComm dim w (gU dim A M)ᴴ :=
  (gU_padComm dim A M w hw).conjTranspose

/-! ### The action on a label whose band is clear -/

/-- the action on a label whose band is clear -/
theorem gU_vec (dim A M : Nat) (hfit : ∀ i, i < M → A + 1 + 3 * i < dim) (f : Nat → Bool)
    (hf : ∀ i, i < M → f (A + 1 + 3 * i) = false) :
    gU dim A M * f_to_vec dim f =
      ∑ s ∈ Finset.range (2 ^ M),
        (GradientPrepFramed.gph M s / (Real.sqrt ((2 : ℝ) ^ M) : ℂ)) •
          f_to_vec dim (bandOverW f (ScatterBandFramed.wire A) M s) := by
  rw [gU, Matrix.mul_assoc, bandMatW_on_band_zero dim f (ScatterBandFramed.wire A) M hfit
    (ScatterBandFramed.wire_inj A M) hf, sqrt2_half_pow, Matrix.mul_smul, Matrix.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  have hph : rzPhase (gpWire A) (gradAngle M) M (bandOverW f (ScatterBandFramed.wire A) M s) =
      GradientPrepFramed.gph M s := by
    rw [GradientPrepFramed.gph, ← gradPhase_eq M s (Finset.mem_range.mp hs)]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    show (if bandOverW f (ScatterBandFramed.wire A) M s (ScatterBandFramed.wire A i) then _
      else _) = _
    rw [bandOverW_at _ _ _ M i hi (ScatterBandFramed.wire_inj A M)]
  rw [rzMat_on_basis dim (gpWire A) (gradAngle M) M hfit, smul_smul, hph]
  congr 1
  ring

/-! ### Band projectors, key branches and reset chains off the band -/

theorem gU_bandProj (dim A M : Nat) (ws : List Nat) (b : Nat → Bool)
    (hws : ∀ q ∈ ws, ∀ i, i < M → A + 1 + 3 * i ≠ q) :
    bandProj dim ws b * gU dim A M = gU dim A M * bandProj dim ws b :=
  gU_comm dim A M _ (fun i hi ↦ PadComm.bandProj ws b (fun q hq ↦ (hws q hq i hi).symm))

theorem gU_bandProj' (dim A M : Nat) (ws : List Nat) (b : Nat → Bool)
    (hws : ∀ q ∈ ws, ∀ i, i < M → A + 1 + 3 * i ≠ q) :
    bandProj dim ws b * (gU dim A M)ᴴ = (gU dim A M)ᴴ * bandProj dim ws b :=
  gU_comm' dim A M _ (fun i hi ↦ PadComm.bandProj ws b (fun q hq ↦ (hws q hq i hi).symm))

theorem gU_conj_comm {dim : Nat} {P G : Square dim} (h : P * G = G * P) (X : DensityMat dim) :
    P * (G * X * Gᴴ) * Pᴴ = G * (P * X * Pᴴ) * Gᴴ := by
  have h2 : Gᴴ * Pᴴ = Pᴴ * Gᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, h]
  calc P * (G * X * Gᴴ) * Pᴴ = (P * G) * X * (Gᴴ * Pᴴ) := by simp only [Matrix.mul_assoc]
    _ = (G * P) * X * (Pᴴ * Gᴴ) := by rw [h, h2]
    _ = G * (P * X * Pᴴ) * Gᴴ := by simp only [Matrix.mul_assoc]

theorem gU_keyBranch (dim A M : Nat) (ws : List Nat)
    (hws : ∀ q ∈ ws, ∀ i, i < M → A + 1 + 3 * i ≠ q) (m : Nat) (X : DensityMat dim) :
    HoareLoop3Coherent.keyBranch dim ws m (gU dim A M * X * (gU dim A M)ᴴ) =
      gU dim A M * HoareLoop3Coherent.keyBranch dim ws m X * (gU dim A M)ᴴ :=
  gU_conj_comm (gU_bandProj dim A M ws (Nat.testBit m) hws) X

theorem gU_keyBranch' (dim A M : Nat) (ws : List Nat)
    (hws : ∀ q ∈ ws, ∀ i, i < M → A + 1 + 3 * i ≠ q) (m : Nat) (X : DensityMat dim) :
    HoareLoop3Coherent.keyBranch dim ws m ((gU dim A M)ᴴ * X * gU dim A M) =
      (gU dim A M)ᴴ * HoareLoop3Coherent.keyBranch dim ws m X * gU dim A M := by
  have h := gU_conj_comm (gU_bandProj' dim A M ws (Nat.testBit m) hws) X
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem gU_forget (dim A M : Nat) (K : List Nat)
    (hK : ∀ q ∈ K, ∀ i, i < M → A + 1 + 3 * i ≠ q) (X : DensityMat dim) :
    forgetRest dim K (gU dim A M * X * (gU dim A M)ᴴ) =
      gU dim A M * forgetRest dim K X * (gU dim A M)ᴴ :=
  forgetRest_conj_comm (gU dim A M) K (fun q hq ↦ gU_padComm dim A M q (hK q hq)) X

theorem gU_forget' (dim A M : Nat) (K : List Nat)
    (hK : ∀ q ∈ K, ∀ i, i < M → A + 1 + 3 * i ≠ q) (X : DensityMat dim) :
    forgetRest dim K ((gU dim A M)ᴴ * X * gU dim A M) =
      (gU dim A M)ᴴ * forgetRest dim K X * gU dim A M := by
  have h := forgetRest_conj_comm (gU dim A M)ᴴ K
    (fun q hq ↦ gU_padComm' dim A M q (hK q hq)) X
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h

#verify_clean gU_unitary
#verify_clean gU_padComm
#verify_clean gU_padComm'
#verify_clean gU_vec
#verify_clean gU_bandProj
#verify_clean gU_keyBranch
#verify_clean gU_keyBranch'
#verify_clean gU_forget
#verify_clean gU_forget'

end FormalRV.Audit.Gidney2025.TopFramed
