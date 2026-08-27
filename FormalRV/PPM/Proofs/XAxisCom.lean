/-
  FormalRV.PPM.Proofs.XAxisCom
  ────────────────────────────
  **THE `X`-AXIS MEASUREMENT AS THE COMPILER EMITS IT — and it IS the `Z` one conjugated by `H`.**

  `ToCirc.measPCircAtWire` handles an `X` factor with a basis change: `toZBasis .x = H w` before the
  ladder and `fromZBasis .x = H w` after.  So the emitted circuit for

      measure X q[Q] Z anc[A] -> m[R]

  is byte-for-byte the `Z q[Q] Z anc[A]` circuit with `H Q` in the two basis-change slots that the
  `Z` case leaves as `skip`.  This file states that, and lifts `MeasPChannel.measP2_channel` across
  the conjugation.

  ## ★ THE AXIS MOVES, NOT JUST THE STATE

  `QuarterRotAssembly.axisMeasWrite_conj` slides a conjugation past a measurement write when the
  operator COMMUTES with the measured projector.  `H_Q` does NOT — it is precisely what turns `Z_Q`
  into `X_Q`.  So §1 proves the other rule: conjugating a measurement write conjugates its AXIS,
  with the outcome label untouched.
-/
import FormalRV.PPM.Proofs.QuarterRotAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.XAxisCom

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.MeasPChannel
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.QuarterRotAssembly
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 ★★★★★★ **CONJUGATING A MEASUREMENT WRITE CONJUGATES ITS AXIS** -/

theorem axisMeasWrite_conj_axis (dim R : Nat) (P : SAInv dim) (U : Square dim)
    (hL : Uᴴ * U = 1) (hRu : U * Uᴴ = 1)
    (hUX : U * pad_u dim R σx = pad_u dim R σx * U)
    (τ : DensityMat dim) :
    U * axisMeasWrite dim R P τ * Uᴴ
      = axisMeasWrite dim R (P.conj U hL hRu) (U * τ * Uᴴ) := by
  have hUhX : Uᴴ * pad_u dim R σx = pad_u dim R σx * Uᴴ := by
    have h := congrArg Matrix.conjTranspose hUX
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, padX_op_herm] at h
    exact h.symm
  have hproj : ∀ b : Bool, (P.conj U hL hRu).proj b = U * P.proj b * Uᴴ :=
    fun b => (SAInv.proj_conj P U hL hRu b).symm
  have sand : ∀ b : Bool,
      U * (P.proj b * τ * P.proj b) * Uᴴ
        = (P.conj U hL hRu).proj b * (U * τ * Uᴴ) * (P.conj U hL hRu).proj b := by
    intro b
    rw [hproj]
    symm
    calc (U * P.proj b * Uᴴ) * (U * τ * Uᴴ) * (U * P.proj b * Uᴴ)
        = U * P.proj b * ((Uᴴ * U) * (τ * ((Uᴴ * U) * (P.proj b * Uᴴ)))) := by
          simp only [Matrix.mul_assoc]
      _ = U * P.proj b * (τ * (P.proj b * Uᴴ)) := by
          rw [hL, Matrix.one_mul, Matrix.one_mul]
      _ = U * (P.proj b * τ * P.proj b) * Uᴴ := by
          simp only [Matrix.mul_assoc]
  rw [axisMeasWrite, axisMeasWrite, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc U * (pad_u dim R σx * (P.proj true * τ * P.proj true) * pad_u dim R σx) * Uᴴ
        = (U * pad_u dim R σx) * (P.proj true * τ * P.proj true)
            * (pad_u dim R σx * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim R σx * U) * (P.proj true * τ * P.proj true)
            * (Uᴴ * pad_u dim R σx) := by
          rw [hUX, ← hUhX]
      _ = pad_u dim R σx * (U * (P.proj true * τ * P.proj true) * Uᴴ)
            * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [sand true]
  · exact sand false

/-- ★ The same, specialised to a HERMITIAN conjugator so no rewrite has to reach under the
dependent proof arguments of `SAInv.conj`. -/
theorem axisMeasWrite_conj_axis_herm (dim R : Nat) (P : SAInv dim) (U : Square dim)
    (hL : Uᴴ * U = 1) (hRu : U * Uᴴ = 1)
    (hUX : U * pad_u dim R σx = pad_u dim R σx * U)
    (hHerm : Uᴴ = U) (τ : DensityMat dim) :
    U * axisMeasWrite dim R P τ * U
      = axisMeasWrite dim R (P.conj U hL hRu) (U * τ * U) := by
  have h := axisMeasWrite_conj_axis dim R P U hL hRu hUX τ
  simpa only [hHerm] using h

/-! ## §2 THE EMITTED `X`-AXIS CIRCUIT -/

/-- `measure X q[Q] Z anc[A] -> m[R]`, exactly as `measPCircAtWire` emits it: the `Z⊗Z` circuit with
`H Q` in the two basis-change slots. -/
noncomputable def measP2XCom (dim Q A M R : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H Q))) Com.cskip)
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q M)))
                (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip)
        (Com.useq
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
                    (Com.embedU (BaseUCom.CNOT Q M)))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H Q))) Com.cskip))))

/-- ★ **THE EMITTED `X` CIRCUIT IS THE EMITTED `Z` CIRCUIT CONJUGATED BY `H_Q`** — and stated in
the compiler's own vocabulary (`uc_eval`), it is `rfl`: the two `Com`s differ ONLY in the two
basis-change slots, which `c_eval` reduces definitionally. -/
theorem measP2XCom_eval_uc (dim Q A M R : Nat) (σ : DensityMat dim) :
    c_eval (measP2XCom dim Q A M R) σ
      = uc_eval (BaseUCom.H Q : BaseUCom dim)
          * c_eval (measP2Com dim Q A M R)
              (uc_eval (BaseUCom.H Q : BaseUCom dim) * σ
                * (uc_eval (BaseUCom.H Q : BaseUCom dim))ᴴ)
          * (uc_eval (BaseUCom.H Q : BaseUCom dim))ᴴ := rfl

theorem measP2XCom_eval (dim Q A M R : Nat) (σ : DensityMat dim) :
    c_eval (measP2XCom dim Q A M R) σ
      = pad_u dim Q hMatrix
          * c_eval (measP2Com dim Q A M R) (pad_u dim Q hMatrix * σ * pad_u dim Q hMatrix)
          * pad_u dim Q hMatrix := by
  have h := measP2XCom_eval_uc dim Q A M R σ
  rwa [uc_eval_H_pad, padH_herm] at h

/-! ## §3 ★★★★★★ **THE `X`-AXIS CHANNEL** -/

theorem measP2X_channel (dim Q A M R : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hR : R < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M)
    (hRQ : R ≠ Q) (hRA : R ≠ A) (hRM : R ≠ M)
    (σ : DensityMat dim) (hσ : CleanAt dim M σ) :
    c_eval (measP2XCom dim Q A M R) σ
      = axisMeasWrite dim R
          ((padZZ dim Q A hQ hA hQA).conj (pad_u dim Q hMatrix)
            (by rw [padH_herm]; exact padH_sq dim Q hQ)
            (by rw [padH_herm]; exact padH_sq dim Q hQ)) σ := by
  have hHh : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := padH_herm dim Q
  have hHX : pad_u dim Q hMatrix * pad_u dim R σx = pad_u dim R σx * pad_u dim Q hMatrix :=
    pad_u_disjoint_comm' dim Q R hMatrix σx (Ne.symm hRQ)
  have hMclean : CleanAt dim M (pad_u dim Q hMatrix * σ * pad_u dim Q hMatrix) := by
    have h := MeasBridge.cleanAt_conj dim M (pad_u dim Q hMatrix)
      (MeasBridge.projA_comm_pad dim M Q hM hQ (Ne.symm hQM) hMatrix) σ hσ
    rwa [hHh] at h
  rw [measP2XCom_eval, measP2_channel dim Q A M R hQ hA hM hR hQA hQM hAM hRQ hRA hRM _ hMclean]
  have hstep := axisMeasWrite_conj_axis_herm dim R (padZZ dim Q A hQ hA hQA)
    (pad_u dim Q hMatrix)
    (by rw [padH_herm]; exact padH_sq dim Q hQ)
    (by rw [padH_herm]; exact padH_sq dim Q hQ) hHX hHh
    (pad_u dim Q hMatrix * σ * pad_u dim Q hMatrix)
  rw [hstep]
  congr 1
  calc pad_u dim Q hMatrix * (pad_u dim Q hMatrix * σ * pad_u dim Q hMatrix)
        * pad_u dim Q hMatrix
      = (pad_u dim Q hMatrix * pad_u dim Q hMatrix) * σ
          * (pad_u dim Q hMatrix * pad_u dim Q hMatrix) := by
        simp only [Matrix.mul_assoc]
    _ = σ := by rw [padH_sq dim Q hQ, Matrix.one_mul, Matrix.mul_one]

#print axioms axisMeasWrite_conj_axis
#print axioms measP2XCom_eval
#print axioms measP2X_channel

end FormalRV.PPM.Proofs.XAxisCom
