import FormalRV.QParamPPM.CczTeleport.Capsule

/-!
# Commands related by a Hadamard on one wire

`HRel t C' C`: `C'` is `C` conjugated by `H` on the wire `t`.  The relation is closed under
sequence (`HRel.useq`) and under a guard on another wire (`HRel.meas`); a command that does not
touch `t` is related to itself (`HRel.fresh`); and the X-basis pieces of a template are related
to its Z-basis pieces: a recorded parity measurement (`hrel_meas_x1`, `hrel_meas_x2`,
`hrel_meas_x3`) and a frame (`hrel_frame_x`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-- `H` on the wire `t`. -/
noncomputable abbrev hP (dim t : Nat) : Square dim := pad_u dim t hMatrix

theorem hMatrix_herm : hMatrixᴴ = hMatrix := hMatrix_conjTranspose

theorem hP_herm (t : Nat) : (hP dim t)ᴴ = hP dim t := by
  rw [hP, pad_u_conjTranspose, hMatrix_herm]

theorem hP_sq {t : Nat} (ht : t < dim) : hP dim t * hP dim t = 1 := by
  rw [hP, pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id ht]

theorem conjBy_hP_hP {t : Nat} (ht : t < dim) (σ : DensityMat dim) :
    conjBy (hP dim t) (conjBy (hP dim t) σ) = σ := by
  rw [← conjBy_mul, hP_sq ht, conjBy_one]

/-- `C'` is `C` conjugated by `H` on the wire `t`. -/
def HRel (t : Nat) (C' C : BaseCom dim) : Prop :=
  ∀ σ, c_eval C' σ = conjBy (hP dim t) (c_eval C (conjBy (hP dim t) σ))

theorem HRel.useq {t : Nat} (ht : t < dim) {A' A B' B : BaseCom dim} (ha : HRel t A' A)
    (hb : HRel t B' B) : HRel t (Com.useq A' B') (Com.useq A B) := by
  intro σ
  rw [c_eval_useq_rw, c_eval_useq_rw, ha, hb, conjBy_hP_hP ht]

/-- A command that does not touch `t` commutes with `H` on `t`. -/
theorem HRel.fresh {t : Nat} (ht : t < dim) (C : BaseCom dim) (h : ComFresh t C) :
    HRel t C C := by
  intro σ
  have hl := resourceLocal_c_eval_of_fresh hMatrix ht C h
  have := hl (conjBy (hP dim t) σ)
  simp only [conjBy, hP_herm] at this ⊢
  rw [this]
  have e : hP dim t * (hP dim t * σ * hP dim t) * hP dim t = σ := by
    simp only [← Matrix.mul_assoc]
    rw [hP_sq ht, Matrix.one_mul, Matrix.mul_assoc, hP_sq ht, Matrix.mul_one]
  rw [e]

theorem proj_hP_comm {t r : Nat} (hrt : r ≠ t) (b : Bool) :
    BaseUCom.proj r dim b * hP dim t = hP dim t * BaseUCom.proj r dim b :=
  pad_u_disjoint_comm' dim r t _ _ hrt

/-- A guard on a record other than `t` keeps the relation. -/
theorem HRel.meas {t r : Nat} (ht : t < dim) (hrt : r ≠ t) {A' A : BaseCom dim}
    (ha : HRel t A' A) : HRel t (Com.meas r A' Com.cskip) (Com.meas r A Com.cskip) := by
  intro σ
  simp only [c_eval_meas, c_eval_skip, BaseUCom.proj_conjTranspose]
  rw [ha]
  have k : ∀ b, BaseUCom.proj r dim b * conjBy (hP dim t) σ * BaseUCom.proj r dim b =
      conjBy (hP dim t) (BaseUCom.proj r dim b * σ * BaseUCom.proj r dim b) := by
    intro b
    simp only [conjBy, hP_herm, ← Matrix.mul_assoc, proj_hP_comm hrt]
    simp only [Matrix.mul_assoc, proj_hP_comm hrt]
  have hadd : ∀ x y : DensityMat dim,
      conjBy (hP dim t) (x + y) = conjBy (hP dim t) x + conjBy (hP dim t) y := fun x y ↦ by
    simp only [conjBy, Matrix.mul_add, Matrix.add_mul]
  rw [k true, k false, hadd, conjBy_hP_hP ht]

theorem HRel.skip (t : Nat) (ht : t < dim) : HRel t (Com.cskip : BaseCom dim) Com.cskip := by
  intro σ; simp only [c_eval_skip, conjBy_hP_hP ht]

theorem hMatrix_σz_hMatrix' : hMatrix * σz * hMatrix = σx := by
  rw [Matrix.mul_assoc, σz_mul_hMatrix, ← Matrix.mul_assoc, hMatrix_mul_hMatrix, σi_eq_one,
    Matrix.one_mul]

/-- An X-frame channel on `t` is the H-conjugate of a Z-frame channel. -/
theorem hrel_frame {t : Nat} (ht : t < dim) {F' F : BaseCom dim}
    (hF' : ∀ σ, c_eval F' σ = conjBy (pad_u dim t σx) σ)
    (hF : ∀ σ, c_eval F σ = conjBy (pad_u dim t σz) σ) : HRel t F' F := by
  intro σ
  rw [hF', hF, ← conjBy_mul, ← conjBy_mul, hP, pad_u_mul_pad_u, pad_u_mul_pad_u,
    hMatrix_σz_hMatrix']

/-- A recorded parity with the target read in X is the Z one conjugated by `H` (target first). -/
theorem hrel_meas_x1 {t : Nat} (ht : t < dim) (M r w : Nat) :
    HRel t (measurementCom dim M r [⟨t, .x⟩, ⟨w, .z⟩])
      (measurementCom dim M r [⟨t, .z⟩, ⟨w, .z⟩]) := by
  intro σ
  simp only [measurementCom, basisPreCom, basisPostCom, List.foldl, preCom, postCom,
    c_eval_useq_rw, c_eval_skip_rw, c_eval_embedU_conj, uc_eval_H_eq, List.map]

/-- The same, with a data factor before the target (the joint fix-up quarter). -/
theorem hrel_meas_x2 {t : Nat} (ht : t < dim) (M r u A : Nat) :
    HRel t (measurementCom dim M r [⟨u, .z⟩, ⟨t, .x⟩, ⟨A, .z⟩])
      (measurementCom dim M r [⟨u, .z⟩, ⟨t, .z⟩, ⟨A, .z⟩]) := by
  intro σ
  simp only [measurementCom, basisPreCom, basisPostCom, List.foldl, preCom, postCom,
    c_eval_useq_rw, c_eval_skip_rw, c_eval_embedU_conj, uc_eval_H_eq, List.map]

/-- The same, for a quarter on the target alone. -/
theorem hrel_meas_x3 {t : Nat} (ht : t < dim) (M r A : Nat) :
    HRel t (measurementCom dim M r [⟨t, .x⟩, ⟨A, .z⟩])
      (measurementCom dim M r [⟨t, .z⟩, ⟨A, .z⟩]) :=
  hrel_meas_x1 ht M r A

end FormalRV.QParamPPM.CczTeleport
