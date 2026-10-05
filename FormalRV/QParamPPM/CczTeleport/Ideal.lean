import FormalRV.QParamPPM.CczTeleport.Capsule
import FormalRV.QParamSpecPPM.Certificates.PendingApproximation

/-!
# The seven rotations of a Toffoli are the template's `CCZ`

The ideal semantics of P3's `ccz(a, b, c)` group (`cczRotsSym`) is conjugation by `CCZ` on the
evaluated wires (`ccz_ideal`): the rotations are `CczAlgebra.tRots_ccz` up to a global phase.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation (conjBy_smul)
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView FormalRV.QParamPPM.CczTeleport
open FormalRV.Framework.EightTToCCZ (ω)
open FormalRV.PauliRotation (rotOf axisMat)
open FormalRV.Descent
open FormalRV.QParamPPM (RotSym PFactorS)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {n : Nat}

/-- `rotOf (π/8)` is the `T` form of `tRots_ccz`, up to the phase `e^{-iπ/8}`. -/
theorem rotOf_eighth (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rotOf (Real.pi / 8) P =
      Complex.exp (-(Complex.I * (Real.pi / 8))) • (eigP P + ω • eigM P) := by
  rw [rotOf_eig]
  have hω : ω = Complex.exp (Complex.I * (Real.pi / 4)) := rfl
  have e1 : ((Real.cos (Real.pi / 8) : ℂ) - Real.sin (Real.pi / 8) * Complex.I) =
      Complex.exp (-(Complex.I * (Real.pi / 8))) := by
    rw [show -(Complex.I * (Real.pi / 8 : ℂ)) = ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e2 : ((Real.cos (Real.pi / 8) : ℂ) + Real.sin (Real.pi / 8) * Complex.I) =
      Complex.exp (-(Complex.I * (Real.pi / 8))) * ω := by
    rw [hω, ← Complex.exp_add, show -(Complex.I * (Real.pi / 8 : ℂ)) +
      Complex.I * (Real.pi / 4) = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e1, e2, smul_add, smul_smul]

/-- `rotOf (-π/8)` is the `T†` form, up to the phase `e^{iπ/8}`. -/
theorem rotOf_neg_eighth (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rotOf (-(Real.pi / 8)) P =
      Complex.exp (Complex.I * (Real.pi / 8)) • (eigP P + star ω • eigM P) := by
  rw [rotOf_eig]
  have hω : star ω = Complex.exp (-(Complex.I * (Real.pi / 4))) := by
    rw [show ω = Complex.exp (Complex.I * (Real.pi / 4)) from rfl, Complex.star_def,
      ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_div₀, map_ofNat]
  have e1 : ((Real.cos (-(Real.pi / 8)) : ℂ) - Real.sin (-(Real.pi / 8)) * Complex.I) =
      Complex.exp (Complex.I * (Real.pi / 8)) := by
    rw [show Complex.I * (Real.pi / 8 : ℂ) = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e2 : ((Real.cos (-(Real.pi / 8)) : ℂ) + Real.sin (-(Real.pi / 8)) * Complex.I) =
      Complex.exp (Complex.I * (Real.pi / 8)) * star ω := by
    rw [hω, ← Complex.exp_add, show Complex.I * (Real.pi / 8 : ℂ) +
      -(Complex.I * (Real.pi / 4)) = ((-(Real.pi / 8)) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e1, e2, smul_add, smul_smul]

/-! ## The seven rotations -/

theorem axis_z1 {q : Fin n} : axisMat n [⟨(q : Nat), .z⟩] = zW q := by
  rw [axisMat_single]; rfl

theorem axis_zz {q r : Fin n} (h : q ≠ r) :
    axisMat n [⟨(q : Nat), .z⟩, ⟨(r : Nat), .z⟩] = zW q * zW r := by
  rw [FormalRV.QParamSpecPPM.GateDictionary.axisMat_cons_distinct n _ _
    (by simpa using fun e ↦ h (Fin.ext e)), axis_z1, axis_z1]

theorem axis_zzz {q r s : Fin n} (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    axisMat n [⟨(q : Nat), .z⟩, ⟨(r : Nat), .z⟩, ⟨(s : Nat), .z⟩] = zW q * zW r * zW s := by
  rw [FormalRV.QParamSpecPPM.GateDictionary.axisMat_cons_distinct n _ _
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]; exact ⟨fun e ↦ hqr (Fin.ext e), fun e ↦ hqs (Fin.ext e)⟩), axis_z1, axis_zz hrs,
    Matrix.mul_assoc]

/-- The phase the seven rotations carry. -/
noncomputable def tPhase7 : ℂ :=
  Complex.exp (-(Complex.I * (Real.pi / 8))) ^ 4 * Complex.exp (Complex.I * (Real.pi / 8)) ^ 3

theorem tPhase7_norm : tPhase7 * star tPhase7 = 1 := by
  unfold tPhase7
  set e := Complex.exp (Complex.I * (Real.pi / 8))
  set e' := Complex.exp (-(Complex.I * (Real.pi / 8)))
  have he : e * e' = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hs : star e = e' := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_div₀, map_ofNat]
  have hs' : star e' = e := by rw [← hs, star_star]
  simp only [star_mul', star_pow, hs, hs']
  rw [show e' ^ 4 * e ^ 3 * (e ^ 4 * e' ^ 3) = (e * e') ^ 7 by ring, he, one_pow]

/-- ★ **P3's `ccz(a, b, c)` group is `CCZ`** on the wire operators, up to a phase. -/
theorem denote_cczRots {q r s : Fin n} (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    RotN.denoteSeq n
      [⟨false, ⟨3⟩, [⟨q, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨r, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨s, .z⟩]⟩,
       ⟨true, ⟨3⟩, [⟨q, .z⟩, ⟨r, .z⟩]⟩, ⟨true, ⟨3⟩, [⟨q, .z⟩, ⟨s, .z⟩]⟩,
       ⟨true, ⟨3⟩, [⟨r, .z⟩, ⟨s, .z⟩]⟩, ⟨false, ⟨3⟩, [⟨q, .z⟩, ⟨r, .z⟩, ⟨s, .z⟩]⟩] =
      tPhase7 • ccz3 (zW q) (zW r) (zW s) := by
  have h8 : Real.pi / 2 ^ 3 = Real.pi / 8 := by norm_num
  simp only [RotN.denoteSeq, RotN.denote, FormalRV.Descent.AngleDepth.RotN.theta, FormalRV.Descent.AngleDepth.RAngleN.val, h8, Bool.false_eq_true,
    if_false, if_true, axis_z1, axis_zz hqr, axis_zz hqs, axis_zz hrs, axis_zzz hqr hqs hrs,
    rotOf_eighth, rotOf_neg_eighth, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← tRots_ccz (zW_tri hqr hqs hrs)]
  simp only [Matrix.mul_assoc]
  congr 1
  simp only [tPhase7]
  ring

open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamPPM (cczRotsSym)

/-- ★★ **The ideal semantics of the seven rotations is the template's `CCZ`.** -/
theorem ccz_ideal {dim : Nat} (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (off : Nat)
    (a b c : FormalRV.Shor.Program.GateLang.GExpr) (q r s : Fin dim)
    (hq : off + a.eval env aenv = q) (hr : off + b.eval env aenv = r)
    (hs : off + c.eval env aenv = s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (ρ : DensityMat dim) :
    idealRotations dim env aenv off (cczRotsSym a b c) ρ = conjBy (cczP q r s) ρ := by
  have nqr : (q : Nat) ≠ r := fun e ↦ hqr (Fin.ext e)
  have nqs : (q : Nat) ≠ s := fun e ↦ hqs (Fin.ext e)
  have nrs : (r : Nat) ≠ s := fun e ↦ hrs (Fin.ext e)
  have key : RotN.denoteSeq dim ((cczRotsSym a b c).map (RotSym.eval env aenv off)) =
      tPhase7 • ccz3 (zW q) (zW r) (zW s) := by
    rw [← denote_cczRots hqr hqs hrs]
    simp only [cczRotsSym, List.map_cons, List.map_nil, RotSym.eval, FormalRV.QParamPPM.PReg.offset,
      hq, hr, hs, FormalRV.Symbolic.NExpr.eval]
    simp only [RotN.denoteSeq, RotN.denote, FormalRV.Descent.AngleDepth.RotN.theta]
    rw [FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs]),
      FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct dim _ (by simp [nqr, nqs, nrs])]
  unfold idealRotations
  change rv dim _ * ρ * (rv dim _)ᴴ = _
  rw [key, rv_smul]
  simp only [ccz3, rv_diag3, rv_zW]
  show conjBy (tPhase7 • cczP q r s) ρ = _
  rw [conjBy_smul, tPhase7_norm, one_smul]
  rfl

