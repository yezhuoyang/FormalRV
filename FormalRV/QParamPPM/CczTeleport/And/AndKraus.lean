import FormalRV.QParamPPM.CczTeleport.And.AndAlgebra
import FormalRV.QParamPPM.CczTeleport.Auto.AutoKraus
import FormalRV.QParamPPM.CczTeleport.Auto.AutoSteps
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxCapsule

/-!
# One branch of the AND cell, as padded operators

`andK` is the operator of one branch of the AND cell (docs/design/CCZ_SELECTION_PASS.md §8.17)
as the channel builds it: the preparation of `|CCZ>` and three `|Y+>` on clean sites, the twelve
recorded projectors, the two guarded `CNOT`s and the frames merged per Pauli.  `andK_eq`: it is
`CCX` on the data after the row `rowm m9` on the target, times the six sites' readout states,
scaled by `andCw`.  The wires are `W : Fin 9 → Fin dim`: `W 0`, `W 1` the controls, `W 2` the
target, `W 3 … W 5` the `|CCZ>` sites and `W 6 … W 8` the `|Y+>` sites.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)
open FormalRV.QParamPPM.QuarterRotEncapsulation (prepY)

variable {dim : Nat}

/-- `CNOT` from `u` into `t` on padded wires: `CZ` between two `H` on the target. -/
noncomputable abbrev cnotP (u t : Nat) : Square dim := hP dim t * czN u t * hP dim t

theorem cxW_eq {u t : Fin dim} (hut : u ≠ t) :
    cxW u t = wireOp dim t hMatrix * czW u t * wireOp dim t hMatrix := by
  have h := hzConj_cxW hut
  have e : czW u t = Matrix.diagonal (fun i ↦ sgn (bitOf i u && bitOf i t)) := by
    simp only [czW, zW, wireOp_Z_diag, eigP_diagonal, eigM_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_add]
    congr 1
    funext i
    cases bitOf i u <;> cases bitOf i t <;> simp [sgn] <;> norm_num
  rw [e, ← h]
  simp only [Matrix.mul_assoc]
  rw [wireOp_h_sq, Matrix.mul_one, ← Matrix.mul_assoc, wireOp_h_sq, Matrix.one_mul]

theorem rv_cxW_cnotP {u t : Fin dim} (hut : u ≠ t) : rv dim (cxW u t) = cnotP u t := by
  rw [cxW_eq hut, rv_mul, rv_mul, rv_wireOp, rv_czW]

theorem ccxW_eq {a b t : Fin dim} (hat : a ≠ t) (hbt : b ≠ t) :
    ccxW a b t = wireOp dim t hMatrix * ccz3 (zW a) (zW b) (zW t) * wireOp dim t hMatrix := by
  have h := hzConj_ccxW hat hbt
  have e : ccz3 (zW a) (zW b) (zW t) = cczW a b t := by
    simp only [ccz3, zW, wireOp_Z_diag, diag3_diagonal, cczW]
  rw [e, ← h]
  simp only [Matrix.mul_assoc]
  rw [wireOp_h_sq, Matrix.mul_one, ← Matrix.mul_assoc, wireOp_h_sq, Matrix.one_mul]

theorem rv_ccxW_ccxP {a b t : Fin dim} (hat : a ≠ t) (hbt : b ≠ t) :
    rv dim (ccxW a b t) = ccxP a b t := by
  rw [ccxW_eq hat hbt, rv_mul, rv_mul, rv_wireOp]
  simp only [ccz3, rv_diag3, rv_zW]
  rfl

section cell

variable (W : Fin 9 → Fin dim)

/-- The cell's preparation on clean sites: `|CCZ>` on `W 3, W 4, W 5`, then `|Y+>` on `W 6`,
`W 7`, `W 8`. -/
noncomputable def andPrepP : Square dim :=
  pad_u dim (W 8) prepY * (pad_u dim (W 7) prepY * (pad_u dim (W 6) prepY *
    prepP (W 3) (W 4) (W 5)))

/-- The twelve recorded projectors on the preparation, in the cell's order. -/
noncomputable def andMeasK (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) : Square dim :=
  projHalf (paulis dim [⟨W 7, .x⟩]) m11 * (projHalf (paulis dim [⟨W 2, .z⟩, ⟨W 7, .z⟩]) m10 *
    (projHalf (paulis dim [⟨W 2, .x⟩]) m9 * (projHalf (paulis dim [⟨W 4, .x⟩]) m8 *
      (projHalf (paulis dim [⟨W 3, .x⟩]) m7 *
        (projHalf (paulis dim [⟨W 1, .z⟩, ⟨W 4, .z⟩]) m6 *
          (projHalf (paulis dim [⟨W 0, .z⟩, ⟨W 3, .z⟩]) m5 *
            (projHalf (paulis dim [⟨W 6, .x⟩]) m4 * (projHalf (paulis dim [⟨W 5, .x⟩]) m3 *
              (projHalf (paulis dim [⟨W 5, .z⟩, ⟨W 6, .z⟩]) m2 *
                (projHalf (paulis dim [⟨W 8, .x⟩]) m1 *
                  (projHalf (paulis dim [⟨W 6, .z⟩, ⟨W 7, .z⟩, ⟨W 8, .z⟩]) m0 *
                    andPrepP W)))))))))))

/-- One branch of the cell: the projectors, the two guarded `CNOT`s into the target, and the
frames `X_t^andEx`, `Z_t^andKz`, `Z_a^andEa`, `Z_b^andEb`. -/
noncomputable def andK (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) : Square dim :=
  ifD (andEb (andK1 m0 m1 m2) m5 m8 m9 m11) (pad_u dim (W 1) σz) *
    (ifD (andEa (andK1 m0 m1 m2) m6 m7 m9 m11) (pad_u dim (W 0) σz) *
      (ifD (andKz (andK1 m0 m1 m2) m9 m11) (pad_u dim (W 2) σz) *
        (ifD (andEx (andC1 m0 m1 m3 m4) m5 m6 m10) (pad_u dim (W 2) σx) *
          (ifD m6 (cnotP (W 0) (W 2)) * (ifD m5 (cnotP (W 1) (W 2)) *
            andMeasK W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11)))))

/-- The six sites' readout states of a branch. -/
noncomputable def andAnc (m1 m3 m4 m7 m8 m11 : Bool) : Square dim :=
  pad_u dim (W 8) (FormalRV.Compile.Passes.Fusion.col 1 (if m1 then -1 else 1)) * pad_u dim (W 5)
    (FormalRV.Compile.Passes.Fusion.col 1 (if m3 then -1 else 1)) *
    pad_u dim (W 6) (FormalRV.Compile.Passes.Fusion.col 1 (if m4 then -1 else 1)) * pad_u dim (W 3)
    (FormalRV.Compile.Passes.Fusion.col 1 (if m7 then -1 else 1)) *
    pad_u dim (W 4) (FormalRV.Compile.Passes.Fusion.col 1 (if m8 then -1 else 1)) * pad_u dim (W 7)
      (FormalRV.Compile.Passes.Fusion.col 1 (if m11 then -1 else 1))

theorem paulis_zzz (u v w : Nat) :
    paulis dim [⟨u, .z⟩, ⟨v, .z⟩, ⟨w, .z⟩] = pad_u dim w σz * pad_u dim v σz * pad_u dim u σz := by
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

theorem andK_rv (hW : Function.Injective W) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) :
    andK W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 =
      rv dim (andKW W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  have nn : ∀ i j : Fin 9, i ≠ j → (W i : Nat) ≠ W j := fun i j h e ↦ hne i j h (Fin.ext e)
  have hZ : (FormalRV.BQCode.Pauli.Z).toMatrix = σz := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hX : (FormalRV.BQCode.Pauli.X).toMatrix = σx := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  unfold andK andKW andMeasK andPrepP
  simp only [hZ, hX, rv_mul, rv_projHalf, rv_wireOp, rv_ifte, rv_one,
    rv_prepW (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide)),
    rv_cxW_cnotP (hne 0 2 (by decide)), rv_cxW_cnotP (hne 1 2 (by decide)), paulis_x, paulis_zzz,
    paulis_zz (nn 2 7 (by decide)), paulis_zz (nn 1 4 (by decide)), paulis_zz (nn 0 3 (by decide)),
    paulis_zz (nn 5 6 (by decide)), ifD]

/-- **One branch of the AND cell is `CCX` after the target's row**, as the channel builds it. -/
theorem andK_eq (hW : Function.Injective W) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) :
    andK W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 =
      andCw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 •
        (ccxP (W 0) (W 1) (W 2) * (andAnc W m1 m3 m4 m7 m8 m11 * pad_u dim (W 2) (rowm m9))) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  rw [andK_rv W hW, and_branch_wire W hW, rv_smul, rv_mul, rv_mul,
    rv_ccxW_ccxP (hne 0 2 (by decide)) (hne 1 2 (by decide)), rv_wireOp]
  unfold andAncW andAnc
  simp only [rv_mul, rv_xD]

end cell

end FormalRV.QParamPPM.CczTeleport
