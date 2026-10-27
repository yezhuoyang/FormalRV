import FormalRV.QParamPPM.CczTeleport.Ideal
import FormalRV.Compile.Passes.Toffoli.ToffoliAlgebra
import FormalRV.QParamSpecPPM.Certificates.PendingApproximation

/-!
# The Toffoli window is `CCX`

P3 and P4 leave a Toffoli as `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` with positive quarters.
On the wire operators this product is `CCX` up to a global phase (`denote_ccxWindow`): the
quarters are `injQ` forms, the seven rotations are `CCZ` (`denote_cczRots`), and
`ToffoliAlgebra.quarter_ccz` with the inverse quarters turns the middle into `CCX`.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.PauliRotation (rotOf axisMat)
open FormalRV.Descent
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {n : Nat}

/-- The quarter's phase. -/
noncomputable def qPhase : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)

theorem qPhase_norm : qPhase * star qPhase = 1 := by
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this]; push_cast; ring
  simp only [qPhase, star_mul', Complex.star_def, Complex.conj_ofReal, map_sub, map_one,
    Complex.conj_I]
  calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - -Complex.I))
      = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
          ((1 - Complex.I) * (1 + Complex.I)) := by ring
    _ = 1 := by rw [h2]; ring_nf; rw [Complex.I_sq]; ring

/-- A positive quarter is the `injQ` form, up to `qPhase`. -/
theorem rotOf_quarter (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rotOf (Real.pi / 4) P = qPhase • injQ P false := by
  rw [rotOf_eig, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [injQ, injPhase, Bool.false_eq_true, if_false, qPhase, smul_add, smul_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- A Pauli step is the Pauli, up to `∓ i`. -/
theorem rotOf_half (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (neg : Bool) :
    rotOf (if neg then -(Real.pi / 2) else Real.pi / 2) P =
      (if neg then Complex.I else -Complex.I) • P := by
  rw [rotOf_eig]
  conv_rhs => rw [← eigP_sub_eigM (P := P)]
  cases neg <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two, smul_sub] <;> module

theorem qm_inv' : qm (FormalRV.BQCode.Pauli.Z).toMatrix true *
    qm (FormalRV.BQCode.Pauli.Z).toMatrix false = 1 := by
  rw [pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem injQ_inv' (w : Fin n) : injQ (zW w) true * injQ (zW w) false = 1 := by
  rw [injQ_qm, injQ_qm, wireOp_mul_same, qm_inv', wireOp_one]

theorem axis_x1 {q : Fin n} :
    axisMat n [⟨(q : Nat), .x⟩] = wireOp n q (FormalRV.BQCode.Pauli.X).toMatrix := by
  rw [axisMat_single]; rfl

/-- `X` on a wire. -/
noncomputable abbrev xW (w : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix

/-- The phase the window carries. -/
noncomputable def winPhase (fneg : Bool) : ℂ :=
  qPhase ^ 4 * (if fneg then Complex.I else -Complex.I) * tPhase7 * Complex.I

/-- ★ **The Toffoli window is `CCX`** on the wire operators, up to a phase. -/
theorem denote_ccxWindow {q r s : Fin n} (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (fneg : Bool) :
    RotN.denoteSeq n
      ([⟨false, ⟨2⟩, [⟨s, .z⟩]⟩, ⟨false, ⟨2⟩, [⟨s, .x⟩]⟩, ⟨fneg, ⟨1⟩, [⟨s, .z⟩]⟩] ++
       ([⟨false, ⟨3⟩, [⟨q, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨r, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨s, .z⟩]⟩,
         ⟨true, ⟨3⟩, [⟨q, .z⟩, ⟨r, .z⟩]⟩, ⟨true, ⟨3⟩, [⟨q, .z⟩, ⟨s, .z⟩]⟩,
         ⟨true, ⟨3⟩, [⟨r, .z⟩, ⟨s, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨q, .z⟩, ⟨r, .z⟩, ⟨s, .z⟩]⟩] ++
        [⟨false, ⟨2⟩, [⟨s, .x⟩]⟩, ⟨false, ⟨2⟩, [⟨s, .z⟩]⟩])) =
      winPhase fneg • ccz3 (zW q) (zW r) (xW s) := by
  have h4 : Real.pi / 2 ^ 2 = Real.pi / 4 := by norm_num
  have h2 : Real.pi / 2 ^ 1 = Real.pi / 2 := by norm_num
  rw [RotN.denoteSeq_append, RotN.denoteSeq_append, denote_cczRots hqr hqs hrs]
  simp only [RotN.denoteSeq, RotN.denote, FormalRV.Descent.AngleDepth.RotN.theta,
    FormalRV.Descent.AngleDepth.RAngleN.val, h4, h2, Bool.false_eq_true, if_false,
    axis_z1, axis_x1, rotOf_quarter, Matrix.one_mul]
  rw [rotOf_half]
  have key := quarter_ccz hqr hqs hrs
  have i1 := injQ_inv (n := n) s
  have i2 := injQ_inv' (n := n) s
  generalize injQ (zW s) false = Qz at i1 i2 ⊢
  generalize injQ (zW s) true = Qz' at i1 i2 key
  generalize injQ (xW s) false = Qx at key ⊢
  generalize ccz3 (zW q) (zW r) (zW s) = C at key ⊢
  generalize ccz3 (zW q) (zW r) (xW s) = X at key ⊢
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : Qz * Qx * (C * (zW s * Qx * Qz)) = Complex.I • X := by
    calc Qz * Qx * (C * (zW s * Qx * Qz)) = Qz * (Qx * C * zW s * Qx) * Qz := by
          simp only [Matrix.mul_assoc]
      _ = Qz * (Complex.I • (Qz' * X * Qz')) * Qz := by rw [key]
      _ = Complex.I • ((Qz * Qz') * X * (Qz' * Qz)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = Complex.I • X := by rw [i1, i2, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc (Qz * Qx) C, e, smul_smul]
  congr 1
  simp only [winPhase]
  ring

theorem winPhase_norm (fneg : Bool) : winPhase fneg * star (winPhase fneg) = 1 := by
  have hq := qPhase_norm
  have ht := tPhase7_norm
  have hI : Complex.I * star Complex.I = 1 := by simp [Complex.star_def]
  have hs : (if fneg then Complex.I else -Complex.I) * star (if fneg then Complex.I else -Complex.I)
      = 1 := by cases fneg <;> simp [Complex.star_def]
  simp only [winPhase, star_mul', star_pow]
  calc qPhase ^ 4 * (if fneg then Complex.I else -Complex.I) * tPhase7 * Complex.I *
        (star qPhase ^ 4 * star (if fneg then Complex.I else -Complex.I) * star tPhase7 *
          star Complex.I)
      = (qPhase * star qPhase) ^ 4 *
          ((if fneg then Complex.I else -Complex.I) * star (if fneg then Complex.I else -Complex.I)) *
          (tPhase7 * star tPhase7) * (Complex.I * star Complex.I) := by ring
    _ = 1 := by rw [hq, hs, ht, hI]; ring

open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamPPM (cczRotsSym RotSym PFactorS)
open FormalRV.Framework FormalRV.Framework.BaseCom

/-- `CCX` on padded wires: the CCZ form with the target's axis `X`. -/
noncomputable abbrev ccxPad {dim : Nat} (q r s : Fin dim) :
    Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  ccz3 (pad_u dim q σz) (pad_u dim r σz) (pad_u dim s σx)

/-- ★★ **The ideal semantics of the Toffoli window is `CCX`.** -/
theorem ccx_ideal {dim : Nat} (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (off : Nat)
    (a b c : FormalRV.Shor.Program.GateLang.GExpr) (q r s : Fin dim)
    (hq : off + a.eval env aenv = q) (hr : off + b.eval env aenv = r)
    (hs : off + c.eval env aenv = s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (e₁ e₂ e₃ e₄ e₅ : FormalRV.Shor.Program.GateLang.GExpr) (fneg : Bool)
    (h₁ : e₁.eval env aenv = 2) (h₂ : e₂.eval env aenv = 2) (h₃ : e₃.eval env aenv = 1)
    (h₄ : e₄.eval env aenv = 2) (h₅ : e₅.eval env aenv = 2) (ρ : DensityMat dim) :
    idealRotations dim env aenv off
      (([⟨false, e₁, [⟨c, .z, .q⟩]⟩, ⟨false, e₂, [⟨c, .x, .q⟩]⟩, ⟨fneg, e₃, [⟨c, .z, .q⟩]⟩] :
          List RotSym) ++
        (cczRotsSym a b c ++ ([⟨false, e₄, [⟨c, .x, .q⟩]⟩, ⟨false, e₅, [⟨c, .z, .q⟩]⟩] :
          List RotSym))) ρ =
      FormalRV.QParamSpecPPM.Junk.conjBy (ccxPad q r s) ρ := by
  have nqr : (q : Nat) ≠ r := fun e ↦ hqr (Fin.ext e)
  have nqs : (q : Nat) ≠ s := fun e ↦ hqs (Fin.ext e)
  have nrs : (r : Nat) ≠ s := fun e ↦ hrs (Fin.ext e)
  have key : RotN.denoteSeq dim
      ((([⟨false, e₁, [⟨c, .z, .q⟩]⟩, ⟨false, e₂, [⟨c, .x, .q⟩]⟩, ⟨fneg, e₃, [⟨c, .z, .q⟩]⟩] :
          List RotSym) ++
        (cczRotsSym a b c ++ ([⟨false, e₄, [⟨c, .x, .q⟩]⟩, ⟨false, e₅, [⟨c, .z, .q⟩]⟩] :
          List RotSym))).map
        (RotSym.eval env aenv off)) = winPhase fneg • ccz3 (zW q) (zW r) (xW s) := by
    rw [← denote_ccxWindow hqr hqs hrs fneg]
    simp only [cczRotsSym, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      RotSym.eval, FormalRV.QParamPPM.PReg.offset, hq, hr, hs, h₁, h₂, h₃, h₄, h₅,
      FormalRV.Symbolic.NExpr.eval]
    simp only [RotN.denoteSeq, RotN.denote, FormalRV.Descent.AngleDepth.RotN.theta]
    repeat rw [FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _
      (by simp [nqr, nqs, nrs])]
  unfold idealRotations
  change rv dim _ * ρ * (rv dim _)ᴴ = _
  rw [key, rv_smul]
  simp only [ccz3, rv_diag3, rv_zW, xW, rv_wireOp, pauliX_eq]
  show FormalRV.QParamSpecPPM.Junk.conjBy (winPhase fneg • ccxPad q r s) ρ = _
  rw [FormalRV.QParamPPM.QuarterRotEncapsulation.conjBy_smul, winPhase_norm, one_smul]
  rfl

#verify_clean denote_ccxWindow
#verify_clean ccx_ideal

end FormalRV.QParamPPM.CczTeleport
