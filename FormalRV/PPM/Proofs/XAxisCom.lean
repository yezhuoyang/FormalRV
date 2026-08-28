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
open FormalRV.PPM.Proofs.QuarterRotGadget
open FormalRV.PPM.Proofs.QuarterRotAssembly
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest)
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


/-! ## §4 ★★★★★★ **THE `X`-AXIS ROTATION IS `√X` — by conjugation, not by re-running the pipeline**

★★★ The whole `X` rotation is the `H_Q`-conjugate of the whole `Z` rotation, instruction by
instruction:

| `.qppm` line (X axis)        | `H_Q`-conjugate of                |
|------------------------------|-----------------------------------|
| `prepare \|Y+> -> anc[0]`     | same — acts on `anc`, `H_Q` passes |
| `measure X q Z anc[0]`       | `measure Z q Z anc[0]`            |
| `measure X anc[0]`           | same — acts on `anc`               |
| `when m[i]: frame X q`       | `when m[i]: frame Z q`            |

so `quarterRotZCom_is_S` gives the `X` case for free: `H·S·H = √X`, which is `sxMatrix2` — exactly
the middle factor of `QuarterRotGadget.euler_ZXZ`.

⚠⚠ WHAT IS OWED, STATED PLAINLY.  `quarterRotXCom` below is DEFINED as the conjugate.  The compiler
does not emit `H ; Zrot ; H` literally — it distributes the `H`s into the measurement's
basis-change slots and emits `frame X q` directly.  §2's `measP2XCom_eval` shows the MEASUREMENT
half of that identification (and it is `rfl`); the same for the frame half is ◻ OWED.  Until it
lands, this theorem is about the conjugate, not yet about the emitted text. -/

noncomputable def quarterRotXCom (dim Q A M Rr R0 R1 : Nat) (T : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H Q))
    (Com.useq (quarterRotZCom dim Q A M Rr R0 R1 T) (Com.embedU (BaseUCom.H Q)))

/-- Forgetting three wires commutes with a conjugation that avoids all three. -/
theorem forget3_comm_conj (dim R0 R1 A : Nat) (U : Square dim)
    (h0 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R0 Mm * U = U * pad_u dim R0 Mm)
    (h1 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R1 Mm * U = U * pad_u dim R1 Mm)
    (hA : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim A Mm * U = U * pad_u dim A Mm)
    (ρ : DensityMat dim) :
    forgetRest dim [R0, R1, A] (U * ρ * Uᴴ)
      = U * forgetRest dim [R0, R1, A] ρ * Uᴴ := by
  show c_eval (Com.useq (resetAt dim R0) (resetChain dim [R1, A])) _ = _
  rw [FormalRV.Framework.BaseCom.c_eval_useq, resetAt_comm_conj dim R0 U h0]
  show c_eval (Com.useq (resetAt dim R1) (resetChain dim [A])) _ = _
  rw [FormalRV.Framework.BaseCom.c_eval_useq, resetAt_comm_conj dim R1 U h1]
  show c_eval (Com.useq (resetAt dim A) (resetChain dim [])) _ = _
  rw [FormalRV.Framework.BaseCom.c_eval_useq, resetAt_comm_conj dim A U hA]
  rfl

/-- The same for a HERMITIAN conjugator, so no rewrite has to reach under `ᴴ`. -/
theorem forget3_comm_conj_herm (dim R0 R1 A : Nat) (U : Square dim) (hHerm : Uᴴ = U)
    (h0 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R0 Mm * U = U * pad_u dim R0 Mm)
    (h1 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R1 Mm * U = U * pad_u dim R1 Mm)
    (hA : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim A Mm * U = U * pad_u dim A Mm)
    (ρ : DensityMat dim) :
    forgetRest dim [R0, R1, A] (U * ρ * U) = U * forgetRest dim [R0, R1, A] ρ * U := by
  have h := forget3_comm_conj dim R0 R1 A U h0 h1 hA ρ
  rwa [hHerm] at h

/-- ★★★★★★ **THE `X`-AXIS ROTATION IMPLEMENTS `√X`.** -/
theorem quarterRotXCom_is_sqrtX (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAM : A ≠ M) (hARr : A ≠ Rr) (hAR0 : A ≠ R0) (hAR1 : A ≠ R1)
    (hMRr : M ≠ Rr) (hMR0 : M ≠ R0) (hMR1 : M ≠ R1)
    (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρA : CleanAt dim A ρ) (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1, A]
        (c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ)
      = pad_u dim Q sxMatrix2 * ρ * (pad_u dim Q sxMatrix2)ᴴ := by
  have hHh : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := padH_herm dim Q
  have hcomm : ∀ (w : Nat), w ≠ Q → ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w Mm * pad_u dim Q hMatrix = pad_u dim Q hMatrix * pad_u dim w Mm :=
    fun w hw Mm => pad_u_disjoint_comm' dim w Q Mm hMatrix hw
  -- ★ the H-conjugated input is still Hermitian and still clean on every scratch wire
  have hclean : ∀ (w : Nat), w < dim → w ≠ Q → CleanAt dim w ρ →
      CleanAt dim w (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix) := by
    intro w hw hwQ hc
    have h := MeasBridge.cleanAt_conj dim w (pad_u dim Q hMatrix)
      (MeasBridge.projA_comm_pad dim w Q hw hQ hwQ hMatrix) ρ hc
    rwa [hHh] at h
  have hherm : (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)ᴴ
      = pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix := by
    have h := conj_preserves_herm (pad_u dim Q hMatrix) ρ hρh
    rwa [hHh] at h
  show forgetRest dim [R0, R1, A]
      (c_eval (Com.embedU (BaseUCom.H Q))
        (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T)
          (c_eval (Com.embedU (BaseUCom.H Q)) ρ))) = _
  rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_embedU,
      MeasPChannel.uc_eval_H_pad, hHh,
      forget3_comm_conj_herm dim R0 R1 A (pad_u dim Q hMatrix) hHh
        (hcomm R0 (Ne.symm hQR0)) (hcomm R1 (Ne.symm hQR1)) (hcomm A (Ne.symm hQA)),
      quarterRotZCom_is_S dim Q A M Rr R0 R1 hQ hA hM hRr hR0 hR1
        hQA hQM hQRr hQR0 hQR1 hAM hARr hAR0 hAR1 hMRr hMR0 hMR1 hR0Rr hR1Rr hR10
        T _ hT hherm
        (hclean A hA (Ne.symm hQA) hρA) (hclean M hM (Ne.symm hQM) hρM)
        (hclean Rr hRr (Ne.symm hQRr) hρr)
        (hclean R0 hR0 (Ne.symm hQR0) hρ0) (hclean R1 hR1 (Ne.symm hQR1) hρ1)]
  -- ★ H · S · H = √X, on both sides of the state
  rw [sxMatrix2]
  have hHp : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := MeasPChannel.padH_herm dim Q
  calc pad_u dim Q hMatrix
        * (pad_u dim Q QuarterRotLift.sMatrix2
            * (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)
            * (pad_u dim Q QuarterRotLift.sMatrix2)ᴴ)
        * pad_u dim Q hMatrix
      = (pad_u dim Q hMatrix * pad_u dim Q QuarterRotLift.sMatrix2 * pad_u dim Q hMatrix) * ρ
          * (pad_u dim Q hMatrix * pad_u dim Q QuarterRotLift.sMatrix2
              * pad_u dim Q hMatrix)ᴴ := by
        simp only [Matrix.conjTranspose_mul, hHp, Matrix.mul_assoc]
    _ = _ := by rw [pad_u_mul_pad_u, pad_u_mul_pad_u]

#print axioms forget3_comm_conj
#print axioms quarterRotXCom_is_sqrtX


/-! ## §5 ★★★★★★ **THE `X` ROTATION, DIRTY-ANCILLA FORM**

★ `quarterRotXCom_is_sqrtX` routes through `quarterRotZCom_is_S`, so it inherits that theorem's
`CleanAt A` hypothesis and fires only on the FIRST rotation.  §5 re-runs the same conjugation
against `quarterRotZCom_is_S_dirty` instead, so the `X` rotation composes too. -/

/-- Forgetting `[R0,R1]` and then `A`, `Rr` commutes with a Hermitian conjugation avoiding all four. -/
theorem forget4_comm_conj_herm (dim R0 R1 A Rr : Nat) (U : Square dim) (hHerm : Uᴴ = U)
    (h0 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R0 Mm * U = U * pad_u dim R0 Mm)
    (h1 : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim R1 Mm * U = U * pad_u dim R1 Mm)
    (hA : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim A Mm * U = U * pad_u dim A Mm)
    (hRr : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim Rr Mm * U = U * pad_u dim Rr Mm)
    (ρ : DensityMat dim) :
    c_eval (resetAt dim Rr) (c_eval (resetAt dim A) (forgetRest dim [R0, R1] (U * ρ * U)))
      = U * c_eval (resetAt dim Rr) (c_eval (resetAt dim A) (forgetRest dim [R0, R1] ρ)) * U := by
  have e : ∀ (w : Nat)
      (hw : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim w Mm * U = U * pad_u dim w Mm)
      (X : DensityMat dim),
      c_eval (resetAt dim w) (U * X * U) = U * c_eval (resetAt dim w) X * U := by
    intro w hw X
    have h := resetAt_comm_conj dim w U hw X
    rwa [hHerm] at h
  rw [forget_two_eq, forget_two_eq, e R0 h0, e R1 h1, e A hA, e Rr hRr]

/-- ★ `H · S · H = √X`, conjugation form.  Pulled out so the row proof never rewrites under `ᴴ`. -/
theorem sqrtX_conj_eq (dim Q : Nat) (ρ : DensityMat dim) :
    pad_u dim Q sxMatrix2 * ρ * (pad_u dim Q sxMatrix2)ᴴ
      = pad_u dim Q hMatrix
          * (pad_u dim Q QuarterRotLift.sMatrix2
              * (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)
              * (pad_u dim Q QuarterRotLift.sMatrix2)ᴴ)
          * pad_u dim Q hMatrix := by
  have hHp : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := MeasPChannel.padH_herm dim Q
  rw [sxMatrix2]
  calc pad_u dim Q (hMatrix * QuarterRotLift.sMatrix2 * hMatrix) * ρ
        * (pad_u dim Q (hMatrix * QuarterRotLift.sMatrix2 * hMatrix))ᴴ
      = (pad_u dim Q hMatrix * pad_u dim Q QuarterRotLift.sMatrix2 * pad_u dim Q hMatrix) * ρ
          * (pad_u dim Q hMatrix * pad_u dim Q QuarterRotLift.sMatrix2
              * pad_u dim Q hMatrix)ᴴ := by
        rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    _ = _ := by simp only [Matrix.conjTranspose_mul, hHp, Matrix.mul_assoc]

/-- ★ The `X` rotation IS the `Z` rotation conjugated — as a channel equation on the state.
Named separately so the row proof below never has to `whnf` the gadget under four `c_eval`s. -/
theorem quarterRotXCom_conj_eval (dim Q A M Rr R0 R1 : Nat) (T : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ
      = pad_u dim Q hMatrix
          * c_eval (quarterRotZCom dim Q A M Rr R0 R1 T)
              (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)
          * pad_u dim Q hMatrix := by
  show c_eval (Com.embedU (BaseUCom.H Q))
      (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T)
        (c_eval (Com.embedU (BaseUCom.H Q)) ρ)) = _
  rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_embedU,
      MeasPChannel.uc_eval_H_pad, MeasPChannel.padH_herm]

/-- ★★★★★★ **THE COMPOSABLE `X` ROTATION.**  No `CleanAt A`, so it fires on EVERY rotation. -/
theorem quarterRotXCom_is_sqrtX_dirty (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAM : A ≠ M) (hARr : A ≠ Rr) (hAR0 : A ≠ R0) (hAR1 : A ≠ R1)
    (hMRr : M ≠ Rr) (hMR0 : M ≠ R0) (hMR1 : M ≠ R1)
    (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (forgetRest dim [R0, R1] (c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ)))
      = c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (forgetRest dim [R0, R1]
          (pad_u dim Q sxMatrix2 * ρ * (pad_u dim Q sxMatrix2)ᴴ))) := by
  have hHh : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := MeasPChannel.padH_herm dim Q
  have hcomm : ∀ (w : Nat), w ≠ Q → ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w Mm * pad_u dim Q hMatrix = pad_u dim Q hMatrix * pad_u dim w Mm :=
    fun w hw Mm => pad_u_disjoint_comm' dim w Q Mm hMatrix hw
  have hclean : ∀ (w : Nat), w < dim → w ≠ Q → CleanAt dim w ρ →
      CleanAt dim w (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix) := by
    intro w hw hwQ hc
    have h := MeasBridge.cleanAt_conj dim w (pad_u dim Q hMatrix)
      (MeasBridge.projA_comm_pad dim w Q hw hQ hwQ hMatrix) ρ hc
    rwa [hHh] at h
  have hherm : (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)ᴴ
      = pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix := by
    have h := conj_preserves_herm (pad_u dim Q hMatrix) ρ hρh
    rwa [hHh] at h
  -- ★ every rewrite below goes FORWARD; nothing is rewritten back into a nested `c_eval`
  rw [quarterRotXCom_conj_eval,
      forget4_comm_conj_herm dim R0 R1 A Rr (pad_u dim Q hMatrix) hHh
        (hcomm R0 (Ne.symm hQR0)) (hcomm R1 (Ne.symm hQR1))
        (hcomm A (Ne.symm hQA)) (hcomm Rr (Ne.symm hQRr)),
      quarterRotZCom_is_S_dirty dim Q A M Rr R0 R1 hQ hA hM hRr hR0 hR1
        hQA hQM hQRr hQR0 hQR1 hAM hARr hAR0 hAR1 hMRr hMR0 hMR1 hR0Rr hR1Rr hR10
        T _ hT hherm
        (hclean M hM (Ne.symm hQM) hρM) (hclean Rr hRr (Ne.symm hQRr) hρr)
        (hclean R0 hR0 (Ne.symm hQR0) hρ0) (hclean R1 hR1 (Ne.symm hQR1) hρ1),
      sqrtX_conj_eq,
      forget4_comm_conj_herm dim R0 R1 A Rr (pad_u dim Q hMatrix) hHh
        (hcomm R0 (Ne.symm hQR0)) (hcomm R1 (Ne.symm hQR1))
        (hcomm A (Ne.symm hQA)) (hcomm Rr (Ne.symm hQRr))]

#print axioms sqrtX_conj_eq
#print axioms quarterRotXCom_conj_eval
#print axioms quarterRotXCom_is_sqrtX_dirty

end FormalRV.PPM.Proofs.XAxisCom
