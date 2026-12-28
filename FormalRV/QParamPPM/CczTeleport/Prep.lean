import FormalRV.QParamPPM.CczTeleport.WireBridge
import FormalRV.QPE.ControlledGates

/-!
# The `|CCZ⟩` preparation: `H`, `H`, `CCX`, `H` on three clean wires

The emitted preparation of `|CCZ⟩` on the sites `x y z` is `H x; H y; CCX x y z; H z`, after each
site is reset.  On clean sites it is the `|CCZ⟩` insertion of `CczAlgebra` (`insertOp_ccz`):

* `ccxW`, `rv_ccxW`: `CCX` as wire operators, and the padded gate it is;
* `hzConj_ccxW`: `H_z · CCX · H_z = CCZ`;
* `prep_insert`: the preparation on the clean projector is the insertion.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.Framework.EightTToCCZ (cczPhase)

variable {n : Nat}

/-- `CCX` with controls `x y` and target `z`, as wire operators. -/
noncomputable def ccxW (x y z : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n x proj0 + wireOp n x proj1 * (wireOp n y proj0 + wireOp n y proj1 * wireOp n z σx)

theorem rv_ccxW {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    rv n (ccxW x y z) = uc_eval (BaseUCom.CCX x y z : BaseUCom n) := by
  rw [FormalRV.SQIRPort.uc_eval_CCX_eq_controlled_CNOT (x : Nat) y z x.isLt y.isLt z.isLt
    (fun h ↦ hxy (Fin.ext h)) (fun h ↦ hxz (Fin.ext h)) (fun h ↦ hyz (Fin.ext h))]
  show _ = _ + _ * pad_ctrl n y z σx
  simp only [ccxW, pad_ctrl, rv_add, rv_mul, rv_wireOp]

private theorem proj0_diag : proj0 = Matrix.diagonal (fun c : Fin 2 ↦ if c = 0 then 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

private theorem proj1_diag : proj1 = Matrix.diagonal (fun c : Fin 2 ↦ if c = 1 then 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

private theorem σz_diag : σz = Matrix.diagonal (fun c : Fin 2 ↦ if c = 1 then -1 else 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz]

private theorem hMatrix_sq : hMatrix * hMatrix = 1 := by
  rw [hMatrix_mul_hMatrix, σi_eq_one]

private theorem hMatrix_σx_hMatrix' : hMatrix * σx * hMatrix = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix, σx, σz, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow, Real.sq_sqrt]

theorem wireOp_h_sq (w : Fin n) : wireOp n w hMatrix * wireOp n w hMatrix = 1 := by
  rw [wireOp_mul_same, hMatrix_sq, wireOp_one]

/-- `CCZ` on three wires, as the diagonal of `CczAlgebra`. -/
theorem hzConj_ccxW {x y z : Fin n} (hxz : x ≠ z) (hyz : y ≠ z) :
    wireOp n z hMatrix * (ccxW x y z * wireOp n z hMatrix) = cczW x y z := by
  -- `CCX = A₀ + K · X_z` with `A₀`, `K` off the wire `z`
  have hA : OffWire n z (wireOp n x proj0 + wireOp n x proj1 * wireOp n y proj0) :=
    OffWire.add (offWire_wireOp hxz _)
      (OffWire.mul (offWire_wireOp hxz _) (offWire_wireOp hyz _))
  have hK : OffWire n z (wireOp n x proj1 * wireOp n y proj1) :=
    OffWire.mul (offWire_wireOp hxz _) (offWire_wireOp hyz _)
  have hsplit : ccxW x y z = (wireOp n x proj0 + wireOp n x proj1 * wireOp n y proj0) +
      (wireOp n x proj1 * wireOp n y proj1) * wireOp n z σx := by
    simp only [ccxW, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  have hzx : wireOp n z hMatrix * (wireOp n z σx * wireOp n z hMatrix) = wireOp n z σz := by
    rw [wireOp_mul_same, wireOp_mul_same, ← Matrix.mul_assoc, hMatrix_σx_hMatrix']
  have e : wireOp n z hMatrix * (ccxW x y z * wireOp n z hMatrix) =
      (wireOp n x proj0 + wireOp n x proj1 * wireOp n y proj0) +
        (wireOp n x proj1 * wireOp n y proj1) * wireOp n z σz := by
    rw [hsplit, Matrix.add_mul, Matrix.mul_add, wireOp_comm_mul z hA, wireOp_h_sq, Matrix.mul_one,
      Matrix.mul_assoc, wireOp_comm_mul z hK, hzx]
  rw [e, cczW, proj0_diag, proj1_diag, σz_diag]
  simp only [wireOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1
  funext i
  simp only [bitOf, cczPhase]
  rcases Fin.exists_fin_two.mp ⟨bits i x, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨bits i y, rfl⟩ with hy | hy <;>
    rcases Fin.exists_fin_two.mp ⟨bits i z, rfl⟩ with hz | hz <;>
    simp [hx, hy, hz]

private theorem hMatrix_proj0 :
    hMatrix * proj0 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • FormalRV.Compile.Passes.Fusion.col 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix, proj0, FormalRV.Compile.Passes.Fusion.col, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The preparation on three clean wires is the `|CCZ⟩` insertion.** -/
theorem prep_insert {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    wireOp n z hMatrix * (ccxW x y z * (wireOp n y hMatrix * (wireOp n x hMatrix *
        (wireOp n x proj0 * (wireOp n y proj0 * wireOp n z proj0))))) =
      ((Real.sqrt 8 : ℂ))⁻¹ • (cczW x y z *
        (wireOp n x (FormalRV.Compile.Passes.Fusion.col 1 1) *
        (wireOp n y (FormalRV.Compile.Passes.Fusion.col 1 1) *
        wireOp n z (FormalRV.Compile.Passes.Fusion.col 1 1)))) := by
  -- `H_z H_z = 1` after the `CCX`, then the three `H · |0⟩⟨0|` meet
  rw [show wireOp n z hMatrix * (ccxW x y z * (wireOp n y hMatrix * (wireOp n x hMatrix *
        (wireOp n x proj0 * (wireOp n y proj0 * wireOp n z proj0))))) =
      (wireOp n z hMatrix * (ccxW x y z * wireOp n z hMatrix)) *
        (wireOp n z hMatrix * (wireOp n y hMatrix * (wireOp n x hMatrix *
          (wireOp n x proj0 * (wireOp n y proj0 * wireOp n z proj0))))) by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (wireOp n z hMatrix) (wireOp n z hMatrix), wireOp_h_sq, Matrix.one_mul]]
  rw [hzConj_ccxW hxz hyz]
  have c1 : wireOp n x hMatrix * (wireOp n x proj0 * (wireOp n y proj0 * wireOp n z proj0)) =
      wireOp n x (hMatrix * proj0) * (wireOp n y proj0 * wireOp n z proj0) := by
    rw [← Matrix.mul_assoc, wireOp_mul_same]
  have c2 : wireOp n y hMatrix * (wireOp n x (hMatrix * proj0) * (wireOp n y proj0 *
      wireOp n z proj0)) =
      wireOp n x (hMatrix * proj0) * (wireOp n y (hMatrix * proj0) * wireOp n z proj0) := by
    rw [← Matrix.mul_assoc, wireOp_comm (Ne.symm hxy), Matrix.mul_assoc,
      ← Matrix.mul_assoc (wireOp n y hMatrix), wireOp_mul_same]
  have c3 : wireOp n z hMatrix * (wireOp n x (hMatrix * proj0) * (wireOp n y (hMatrix * proj0) *
      wireOp n z proj0)) =
      wireOp n x (hMatrix * proj0) * (wireOp n y (hMatrix * proj0) *
        wireOp n z (hMatrix * proj0)) := by
    rw [← Matrix.mul_assoc, wireOp_comm (Ne.symm hxz), Matrix.mul_assoc,
      ← Matrix.mul_assoc (wireOp n z hMatrix), wireOp_comm (Ne.symm hyz), Matrix.mul_assoc,
      wireOp_mul_same]
  rw [c1, c2, c3, hMatrix_proj0, wireOp_smul, wireOp_smul, wireOp_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 *
      2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have key : (Real.sqrt 2 / 2) * ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) = (Real.sqrt 8)⁻¹ := by
    rw [h8]
    field_simp
    nlinarith [h2]
  have kc := congrArg (fun r : ℝ ↦ (r : ℂ)) key
  push_cast at kc ⊢
  linear_combination kc

end FormalRV.QParamPPM.CczTeleport
