import FormalRV.QParamPPM.CczTeleport.Auto.AutoAlgebra
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation

/-!
# The AND cell, operator by operator

Wire-operator identities for the Toffoli template of a machine without mixed products
(docs/design/CCZ_SELECTION_PASS.md §8.17).  A parity projector followed by the `X` readout of one
of its wires, on `|+>` under a diagonal, substitutes the parity into the diagonal (`sel_read`,
`zz_read`, `zzz_read`); an `X` readout of a wire the diagonal does not read splits into a column
and a row (`t_read`); `X`, `CNOT` and `CCX` into a `|+>` wire relabel the diagonal (`x_plus`,
`cx_plus'`, `ccx_plus`).  Each identity carries a prefix `N` of operators on other wires, the
readout states the earlier reads left.

The cell on the wires `W : Fin 9 → Fin n` (`W 0`, `W 1` controls, `W 2` target, `W 3 … W 5` the
`|CCZ>` sites, `W 6 … W 8` the `|Y+>` sites): the records 0 to 4 leave the AND state on
`W 3, W 4, W 7` up to two frames (`and_h_stage`); the records 5 to 11, the two guarded `CNOT`s and
the frames leave `CCX` after the row `rowm m9` on the target (`and_tail_stage`, its pointwise
identity decided over the integers in `and_point_int`); together `and_branch_wire`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView
open FormalRV.Framework (σx σz proj0 proj1 hMatrix)
open FormalRV.QParamPPM.CczTeleport (ccxW prepW prep_insert)
open FormalRV.QParamPPM.QuarterRotEncapsulation (prepY)
open FormalRV.Framework.EightTToCCZ (cczPhase)

variable {n : Nat}

local notation "Mat" => Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

theorem sgn_mul_sgn (p q : Bool) : sgn p * sgn q = sgn (xor p q) := by
  cases p <;> cases q <;> simp [sgn]

/-- **A parity projector, then the `X` readout of its wire.**  The diagonal is supported on
`bit w = p`; the readout `X_w = (-1)^s` of `|+>` on `w` leaves `|±>` there and the diagonal at
`w = p`, with the sign `(-1)^(s p)` and weight `1/2`. -/
theorem sel_read (w : Fin n) (p : Fin (2 ^ n) → Bool) (hp : ∀ i c, p (setB i w c) = p i)
    (f : Fin (2 ^ n) → ℂ) (s : Bool) (N M : Mat) (hN : OffWire n w N) :
    xR w s * (Matrix.diagonal (fun i ↦ if bitOf i w = p i then f i else 0) *
        (N * (wireOp n w (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ sgn (s && p i) / 2 * f (setB i w (bitF (p i)))) *
        (N * (xD w s * M)) := by
  rw [← wireOp_comm_mul w hN, xread_diag, wireOp_comm_mul w hN]
  congr 2
  funext i
  simp only [bitOf_setB, ite_true, hp, show decide ((0 : Fin 2) = 1) = false from rfl]
  cases p i <;> cases s <;> simp [sgn, bitF] <;> ring

/-- The surgery `Z_d Z_w` as a diagonal. -/
theorem zzR_diag (d w : Fin n) (m : Bool) :
    zzR d w m = Matrix.diagonal (fun i ↦ if bitOf i w = xor (bitOf i d) m then 1 else 0) := by
  simp only [zzR, zW, wireOp_Z_diag, Matrix.diagonal_mul_diagonal, projHalf_diagonal]
  congr 1
  funext i
  cases bitOf i d <;> cases bitOf i w <;> cases m <;> simp [sgn] <;> norm_num

/-- The triple surgery `Z_u Z_v Z_w` as a diagonal. -/
theorem zzzR_diag (u v w : Fin n) (m : Bool) :
    projHalf (zW w * zW v * zW u) m =
      Matrix.diagonal (fun i ↦ if bitOf i w = xor (xor (bitOf i u) (bitOf i v)) m then 1 else 0) := by
  simp only [zW, wireOp_Z_diag, Matrix.diagonal_mul_diagonal, projHalf_diagonal]
  congr 1
  funext i
  cases bitOf i u <;> cases bitOf i v <;> cases bitOf i w <;> cases m <;> simp [sgn] <;> norm_num

theorem ind_diag_mul (c : Fin (2 ^ n) → Prop) [DecidablePred c] (f : Fin (2 ^ n) → ℂ) (X : Mat) :
    Matrix.diagonal (fun i ↦ if c i then (1 : ℂ) else 0) * (Matrix.diagonal f * X) =
      Matrix.diagonal (fun i ↦ if c i then f i else 0) * X := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  split_ifs <;> simp

/-- **The surgery `Z_d Z_w`, then `X_w`**: `w` takes the bit of `d` shifted by the outcome. -/
theorem zz_read {d w : Fin n} (hdw : d ≠ w) (f : Fin (2 ^ n) → ℂ) (m s : Bool) (N M : Mat)
    (hN : OffWire n w N) :
    xR w s * (zzR d w m * (Matrix.diagonal f * (N * (wireOp n w (col 1 1) * M)))) =
      Matrix.diagonal (fun i ↦ sgn (s && xor (bitOf i d) m) / 2 *
          f (setB i w (bitF (xor (bitOf i d) m)))) * (N * (xD w s * M)) := by
  rw [zzR_diag, ind_diag_mul,
    sel_read w (fun i ↦ xor (bitOf i d) m) (fun i c ↦ by simp only [bitOf_setB_ne _ _ hdw])]
  exact hN

/-- **The surgery `Z_u Z_v Z_w`, then `X_w`**: `w` takes the parity of `u` and `v`, shifted. -/
theorem zzz_read {u v w : Fin n} (huw : u ≠ w) (hvw : v ≠ w) (f : Fin (2 ^ n) → ℂ) (m s : Bool)
    (N M : Mat) (hN : OffWire n w N) :
    xR w s * (projHalf (zW w * zW v * zW u) m *
        (Matrix.diagonal f * (N * (wireOp n w (col 1 1) * M)))) =
      Matrix.diagonal (fun i ↦ sgn (s && xor (xor (bitOf i u) (bitOf i v)) m) / 2 *
          f (setB i w (bitF (xor (xor (bitOf i u) (bitOf i v)) m)))) * (N * (xD w s * M)) := by
  rw [zzzR_diag, ind_diag_mul,
    sel_read w (fun i ↦ xor (xor (bitOf i u) (bitOf i v)) m)
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ huw, bitOf_setB_ne _ _ hvw])]
  exact hN

/-- An `X` readout of a `|+>` wire under a diagonal, past a prefix. -/
theorem x_read (w : Fin n) (f : Fin (2 ^ n) → ℂ) (s : Bool) (N M : Mat) (hN : OffWire n w N) :
    xR w s * (Matrix.diagonal f * (N * (wireOp n w (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ (f (setB i w 0) + (if s then -1 else 1) * f (setB i w 1)) / 2) *
        (N * (xD w s * M)) := by
  rw [← wireOp_comm_mul w hN, xread_diag, wireOp_comm_mul w hN]

/-- The row `|0⟩(⟨0| + (-1)^s ⟨1|)`: what the `X` readout of a wire leaves of its input. -/
noncomputable def rowm (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ := !![1, sgn s; 0, 0]

theorem projHalf_x_split (s : Bool) :
    projHalf (FormalRV.BQCode.Pauli.X).toMatrix s =
      (1 / 2 : ℂ) • (Matrix.diagonal (fun c : Fin 2 ↦ sgn (s && decide (c = 1))) *
        (col 1 1 * rowm s)) := by
  rw [pauliX_eq]
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, rowm, sgn, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The `X` readout of a wire the diagonal does not read**: a `|+>` column under the sign
`(-1)^(s t)`, and the row `rowm s` on the input, with weight `1/2`. -/
theorem t_read (t : Fin n) (f : Fin (2 ^ n) → ℂ) (hf : ∀ i c, f (setB i t c) = f i) (s : Bool)
    (N C M : Mat) (hN : OffWire n t N) (hC : OffWire n t C) :
    xR t s * (Matrix.diagonal f * (N * (C * M))) =
      (1 / 2 : ℂ) • (Matrix.diagonal (fun i ↦ sgn (s && bitOf i t) * f i) *
        (N * (C * (wireOp n t (col 1 1) * (wireOp n t (rowm s) * M))))) := by
  rw [xR_comm_mul (offWire_diagonal hf), xR_comm_mul hN, xR_comm_mul hC, xR, projHalf_wireOp,
    projHalf_x_split, wireOp_smul, ← wireOp_mul_same, ← wireOp_mul_same]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  refine congrArg (fun X ↦ (1 / 2 : ℂ) • X) ?_
  rw [← wireOp_comm_mul t hC, ← wireOp_comm_mul t hN, wireOp_diagonal,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  refine congrArg₂ _ (congrArg Matrix.diagonal ?_) rfl
  funext i
  rw [mul_comm]
  rfl

/-- **`X` on a `|+>` wire under a diagonal** flips the wire in the diagonal. -/
theorem x_plus (t : Fin n) (f : Fin (2 ^ n) → ℂ) (N M : Mat) (hN : OffWire n t N) :
    wireOp n t σx * (Matrix.diagonal f * (N * (wireOp n t (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ f (flipB i t)) * (N * (wireOp n t (col 1 1) * M)) := by
  rw [← Matrix.mul_assoc, x_diag, Matrix.mul_assoc, wireOp_comm_mul t hN, ← Matrix.mul_assoc
    (wireOp n t σx), wireOp_mul_same, σx_col]

/-- `cx_plus` past a prefix. -/
theorem cx_plus' (u t : Fin n) (f : Fin (2 ^ n) → ℂ) (N M : Mat) (hN : OffWire n t N) :
    cxW u t * (Matrix.diagonal f * (N * (wireOp n t (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ f (setB i t (bitF (xor (bitOf i t) (bitOf i u))))) *
        (N * (wireOp n t (col 1 1) * M)) := by
  rw [← wireOp_comm_mul t hN, cx_plus, wireOp_comm_mul t hN]

/-- A `Z` under a diagonal joins it. -/
theorem z_diag_mul (q : Fin n) (f : Fin (2 ^ n) → ℂ) (X : Mat) :
    zW q * (Matrix.diagonal f * X) = Matrix.diagonal (fun i ↦ sgn (bitOf i q) * f i) * X := by
  rw [zW, wireOp_Z_diag, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

/-- **A `CCX` into a `|+>` wire relabels the phase**: the target's bit is XORed with the AND of
the controls. -/
theorem ccx_plus (a b t : Fin n) (f : Fin (2 ^ n) → ℂ) (N M : Mat) (hN : OffWire n t N) :
    ccxW a b t * (Matrix.diagonal f * (N * (wireOp n t (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ f (setB i t (bitF (xor (bitOf i t) (bitOf i a && bitOf i b))))) *
        (N * (wireOp n t (col 1 1) * M)) := by
  have e : ccxW a b t = wireOp n a proj0 + wireOp n a proj1 * cxW b t := rfl
  rw [e, Matrix.add_mul, Matrix.mul_assoc, cx_plus' b t f N M hN, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (wireOp n a proj1), ← Matrix.add_mul, proj0_diagonal, proj1_diagonal,
    wireOp_diagonal, wireOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  congr 2
  funext i
  rcases Fin.exists_fin_two.mp ⟨bits i a, rfl⟩ with h | h
  · have hb : bitOf i a = false := by simp [bitOf, h]
    simp [h, hb, setB_self]
  · have hb : bitOf i a = true := by simp [bitOf, h]
    simp [h, hb]

theorem zzR_swap (d w : Fin n) (m : Bool) : zzR d w m = zzR w d m := by
  simp only [zzR, zW, wireOp_Z_diag, Matrix.diagonal_mul_diagonal, mul_comm]

/-! ## The `|Y+>` columns and the Hadamard stage -/

/-- The phase of a `|Y+>` wire. -/
noncomputable def yph (b : Bool) : ℂ := if b then Complex.I else 1

/-- **`|Y+>` on a clean wire** is `|+>` under the phase `i^bit`, with weight `1/√2`. -/
theorem wire_prepY (q : Fin n) :
    wireOp n q prepY = ((Real.sqrt 2 : ℂ))⁻¹ •
      (Matrix.diagonal (fun i ↦ yph (bitOf i q)) * wireOp n q (col 1 1)) := by
  have e : prepY = ((Real.sqrt 2 : ℂ))⁻¹ •
      (Matrix.diagonal (fun c : Fin 2 ↦ yph (decide (c = 1))) * col 1 1) := by
    unfold prepY
    rw [Matrix.mul_assoc, h_proj0, Matrix.mul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FormalRV.Framework.sMatrix, col, yph, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e, wireOp_smul, ← wireOp_mul_same, wireOp_diagonal]
  rfl

theorem diag_const_mul (k : ℂ) (g : Fin (2 ^ n) → ℂ) :
    Matrix.diagonal (fun i ↦ k * g i) = k • Matrix.diagonal g := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- `t_read` with nothing after the column. -/
theorem t_read0 (t : Fin n) (f : Fin (2 ^ n) → ℂ) (hf : ∀ i c, f (setB i t c) = f i) (s : Bool)
    (N C : Mat) (hN : OffWire n t N) (hC : OffWire n t C) :
    xR t s * (Matrix.diagonal f * (N * C)) =
      (1 / 2 : ℂ) • (Matrix.diagonal (fun i ↦ sgn (s && bitOf i t) * f i) *
        (N * (C * (wireOp n t (col 1 1) * wireOp n t (rowm s))))) := by
  have h := t_read t f hf s N C 1 hN hC
  simpa only [Matrix.mul_one] using! h

/-- A guarded `CNOT` into a `|+>` wire under a diagonal. -/
theorem cxIf_plus (c : Bool) (u t : Fin n) (f : Fin (2 ^ n) → ℂ) (N M : Mat)
    (hN : OffWire n t N) :
    (if c then cxW u t else 1) * (Matrix.diagonal f * (N * (wireOp n t (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ f (setB i t (bitF (xor (bitOf i t) (c && bitOf i u))))) *
        (N * (wireOp n t (col 1 1) * M)) := by
  cases c
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mul, Bool.false_and, Bool.xor_false,
      setB_self]
  · simp only [ite_true, Bool.true_and]
    exact cx_plus' u t f N M hN

/-- A guarded `X` on a `|+>` wire under a diagonal. -/
theorem xIf_plus (c : Bool) (t : Fin n) (f : Fin (2 ^ n) → ℂ) (N M : Mat)
    (hN : OffWire n t N) :
    (if c then wireOp n t σx else 1) * (Matrix.diagonal f * (N * (wireOp n t (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ f (setB i t (bitF (xor (bitOf i t) c)))) *
        (N * (wireOp n t (col 1 1) * M)) := by
  cases c
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mul, Bool.xor_false, setB_self]
  · simp only [ite_true, Bool.xor_true]
    exact x_plus t f N M hN

/-- A guarded `Z` under a diagonal. -/
theorem zIf_diag (c : Bool) (q : Fin n) (f : Fin (2 ^ n) → ℂ) (X : Mat) :
    zIf q c * (Matrix.diagonal f * X) =
      Matrix.diagonal (fun i ↦ sgn (c && bitOf i q) * f i) * X := by
  cases c
  · simp [zIf, sgn]
  · simp only [zIf, ite_true, Bool.true_and]
    exact z_diag_mul q f X

theorem bits_setB_self (i : Fin (2 ^ n)) (t : Fin n) (c : Fin 2) : bits (setB i t c) t = c := by
  unfold setB
  rw [Equiv.apply_symm_apply, Function.update_self]

/-- **`CCX` on the row `rowm s`** of its target: the diagonal `t = a·b` on a `|+>` column. -/
theorem ccx_row (a b t : Fin n) (s : Bool) (N : Mat) (hN : OffWire n t N) :
    ccxW a b t * (N * wireOp n t (rowm s)) =
      Matrix.diagonal (fun i ↦ if bitOf i t = (bitOf i a && bitOf i b) then (1 : ℂ) else 0) *
        (N * (wireOp n t (col 1 1) * wireOp n t (rowm s))) := by
  have e : rowm s = proj0 * (col 1 1 * rowm s) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowm, proj0, col, Matrix.mul_apply, Fin.sum_univ_two]
  conv_lhs => rw [e, ← wireOp_mul_same, ← wireOp_mul_same, ← wireOp_comm_mul t hN, proj0_diagonal,
    wireOp_diagonal, ccx_plus a b t _ N _ hN]
  congr 2
  funext i
  simp only [bits_setB_self]
  cases bitOf i t <;> cases bitOf i a <;> cases bitOf i b <;> simp [bitF]

section cell

variable (W : Fin 9 → Fin n)

/-- The cell's preparation on clean sites: `|CCZ>` on `W 3, W 4, W 5` and `|Y+>` on `W 6, W 7,
W 8`, as one diagonal on `|+>` columns in the order the cell reads them. -/
theorem and_prep_form (hW : Function.Injective W) :
    wireOp n (W 8) prepY * (wireOp n (W 7) prepY * (wireOp n (W 6) prepY *
        prepW (W 3) (W 4) (W 5))) =
      (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ *
          ((Real.sqrt 8 : ℂ))⁻¹))) •
        (Matrix.diagonal (fun i ↦ yph (bitOf i (W 8)) * (yph (bitOf i (W 7)) *
            (yph (bitOf i (W 6)) *
              cczPhase (bitOf i (W 3)) (bitOf i (W 4)) (bitOf i (W 5))))) *
          (1 * (wireOp n (W 8) (col 1 1) * (wireOp n (W 5) (col 1 1) *
            (wireOp n (W 6) (col 1 1) * (wireOp n (W 3) (col 1 1) *
              (wireOp n (W 4) (col 1 1) * wireOp n (W 7) (col 1 1)))))))) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  have oD : ∀ (q : Fin 9) (k : Fin 9), q ≠ k →
      OffWire n (W k) (Matrix.diagonal (fun i ↦ yph (bitOf i (W q)))) := fun q k h ↦
    offWire_diagonal (fun i c ↦ by simp only [bitOf_setB_ne _ _ (hne q k h)])
  have oC : ∀ k : Fin 9, k ≠ 3 → k ≠ 4 → k ≠ 5 →
      OffWire n (W k) (Matrix.diagonal (fun i ↦
        cczPhase (bitOf i (W 3)) (bitOf i (W 4)) (bitOf i (W 5)))) := fun k h3 h4 h5 ↦
    offWire_diagonal (fun i c ↦ by
      simp only [bitOf_setB_ne _ _ (hne 3 k (Ne.symm h3)), bitOf_setB_ne _ _ (hne 4 k (Ne.symm h4)),
        bitOf_setB_ne _ _ (hne 5 k (Ne.symm h5))])
  have sw : ∀ (p q : Fin 9), p ≠ q → ∀ X : Mat,
      wireOp n (W p) (col 1 1) * (wireOp n (W q) (col 1 1) * X) =
        wireOp n (W q) (col 1 1) * (wireOp n (W p) (col 1 1) * X) := fun p q h X ↦
    wireOp_comm_mul (W p) (offWire_wireOp (hne q p (Ne.symm h)) _) _ X
  rw [FormalRV.QParamPPM.CczTeleport.prepW, prep_insert (hne 3 4 (by decide)) (hne 3 5 (by decide))
    (hne 4 5 (by decide)), wire_prepY, wire_prepY, wire_prepY]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, Matrix.one_mul,
    cczW]
  refine congrArg₂ _ ?_ ?_
  · ring
  -- the diagonals to the front
  rw [wireOp_comm_mul (W 8) (oD 7 8 (by decide)), wireOp_comm_mul (W 7) (oD 6 7 (by decide)),
    wireOp_comm_mul (W 8) (oD 6 8 (by decide)), wireOp_comm_mul (W 6) (oC 6 (by decide) (by decide)
      (by decide)), wireOp_comm_mul (W 7) (oC 7 (by decide) (by decide) (by decide)),
    wireOp_comm_mul (W 8) (oC 8 (by decide) (by decide) (by decide)),
    ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
    ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
    ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  -- the columns in reading order: 8 7 6 3 4 5 to 8 5 6 3 4 7
  rw [sw 7 6 (by decide), sw 7 3 (by decide), sw 7 4 (by decide),
    WireView.wireOp_comm (hne 7 5 (by decide)), sw 4 5 (by decide), sw 3 5 (by decide),
    sw 6 5 (by decide)]
  refine congrArg₂ _ (congrArg Matrix.diagonal ?_) rfl
  funext i
  ring

/-- The `Z` exponent the Hadamard stage leaves on the leg: `1 + m0 + m1 + m2`. -/
def andK1 (m0 m1 m2 : Bool) : Bool := !(xor (xor m0 m1) m2)

/-- The `X` exponent the Hadamard stage leaves on the leg: `1 + m0 + m1 + m3 + m4`. -/
def andC1 (m0 m1 m3 m4 : Bool) : Bool := !(xor (xor (xor m0 m1) m3) m4)

/-- The AND state on `(X, Y, V)` up to the leg's frames: `V = X·Y + c`, with the sign
`(-1)^(X·Y·k)`. -/
noncomputable def andG (k c X Y V : Bool) : ℂ :=
  sgn ((X && Y) && k) * (if V = xor (X && Y) c then 1 else 0)

/-- The constant the Hadamard stage leaves. -/
noncomputable def andC4 (m0 m1 m2 m3 m4 : Bool) : ℂ :=
  (if m0 then Complex.I else 1) / 4 * (sgn (m2 && m3) *
    sgn (if m0 then xor m1 (m1 && andC1 m0 m1 m3 m4) else (!m1 && andC1 m0 m1 m3 m4)))

/-- **The Hadamard stage** (records 0 to 4): the three `|Y+>` and the leg `W 5` of `|CCZ>` leave
the AND state on `W 3, W 4, W 7` up to the frames `andK1`, `andC1`, the three read sites in
`|±>`. -/
theorem and_h_stage (hW : Function.Injective W) (m0 m1 m2 m3 m4 : Bool) :
    xR (W 6) m4 * (xR (W 5) m3 * (zzR (W 5) (W 6) m2 * (xR (W 8) m1 *
      (projHalf (zW (W 8) * zW (W 7) * zW (W 6)) m0 *
        (wireOp n (W 8) prepY * (wireOp n (W 7) prepY * (wireOp n (W 6) prepY *
          prepW (W 3) (W 4) (W 5)))))))) =
      (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ *
          ((Real.sqrt 8 : ℂ))⁻¹))) •
        (Matrix.diagonal (fun i ↦ andC4 m0 m1 m2 m3 m4 *
            andG (andK1 m0 m1 m2) (andC1 m0 m1 m3 m4) (bitOf i (W 3)) (bitOf i (W 4))
              (bitOf i (W 7))) *
          ((xD (W 8) m1 * xD (W 5) m3 * xD (W 6) m4) *
            (wireOp n (W 3) (col 1 1) * (wireOp n (W 4) (col 1 1) *
              wireOp n (W 7) (col 1 1))))) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  rw [and_prep_form W hW]
  simp only [Matrix.mul_smul]
  refine congrArg₂ _ rfl ?_
  rw [zzz_read (hne 6 8 (by decide)) (hne 7 8 (by decide)) _ m0 m1 1 _ OffWire.one,
    Matrix.one_mul, zzR_swap,
    zz_read (hne 6 5 (by decide)) _ m2 m3 (xD (W 8) m1) _ (offWire_wireOp (hne 8 5 (by decide)) _),
    ← Matrix.mul_assoc (xD (W 8) m1) (xD (W 5) m3),
    x_read (W 6) _ m4 (xD (W 8) m1 * xD (W 5) m3) _
      (OffWire.mul (offWire_wireOp (hne 8 6 (by decide)) _)
        (offWire_wireOp (hne 5 6 (by decide)) _)),
    ← Matrix.mul_assoc (xD (W 8) m1 * xD (W 5) m3) (xD (W 6) m4)]
  refine congrArg₂ _ (congrArg Matrix.diagonal ?_) rfl
  funext i
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  generalize bitOf i (W 3) = X
  generalize bitOf i (W 4) = Y
  generalize bitOf i (W 7) = V
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> cases X <;> cases Y <;>
    cases V <;>
    simp [andC4, andG, andK1, andC1, sgn, yph, cczPhase] <;> ring_nf

/-- The `Z` exponent on the target: `1 + m0 + m1 + m2 + m9 + m11`. -/
def andKz (k1 m9 m11 : Bool) : Bool := xor k1 (xor m9 m11)

/-- The `X` exponent on the target: `1 + m0 + m1 + m3 + m4 + m10 + m5 m6`. -/
def andEx (c1 m5 m6 m10 : Bool) : Bool := xor c1 (xor m10 (m5 && m6))

/-- The `Z` exponent on the first control: `m7 + m6 k`. -/
def andEa (k1 m6 m7 m9 m11 : Bool) : Bool := xor m7 (m6 && andKz k1 m9 m11)

/-- The `Z` exponent on the second control: `m8 + m5 k`. -/
def andEb (k1 m5 m8 m9 m11 : Bool) : Bool := xor m8 (m5 && andKz k1 m9 m11)

/-- The sign the teleport stage leaves. -/
noncomputable def andSign (k1 c1 m5 m6 m7 m8 m9 m10 m11 : Bool) : ℂ :=
  sgn (m11 && xor (andEx c1 m5 m6 m10) m10) * sgn (m9 && andEx c1 m5 m6 m10) * sgn (m8 && m6) *
    sgn (m7 && m5) * sgn ((m5 && m6) && k1)

/-- A sign as an integer, for decidable identities. -/
def sgnZ (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_cast (b : Bool) : sgn b = ((sgnZ b : ℤ) : ℂ) := by cases b <;> simp [sgn, sgnZ]

set_option maxRecDepth 100000 in
/-- **The teleport stage on one basis state**, over the integers: the offsets of the two
teleported controls, the target's readout and the leg's frames are removed by the two guarded
`CNOT`s and the frames, leaving `T = A·B` and a sign that reads no data bit. -/
theorem and_point_int : ∀ (k1 c1 m5 m6 m7 m8 m9 m10 m11 A B T : Bool),
    sgnZ (andEb k1 m5 m8 m9 m11 && B) * (sgnZ (andEa k1 m6 m7 m9 m11 && A) *
      (sgnZ (andKz k1 m9 m11 && T) *
        (sgnZ (m11 && xor (xor (xor (xor T (andEx c1 m5 m6 m10)) (m6 && A)) (m5 && B)) m10) *
          (sgnZ (m9 && xor (xor (xor T (andEx c1 m5 m6 m10)) (m6 && A)) (m5 && B)) *
            (sgnZ (m8 && xor B m6) * (sgnZ (m7 && xor A m5) *
              (sgnZ ((xor A m5 && xor B m6) && k1) *
                (if xor (xor (xor (xor T (andEx c1 m5 m6 m10)) (m6 && A)) (m5 && B)) m10 =
                    xor (xor A m5 && xor B m6) c1 then 1 else 0)))))))) =
      sgnZ (m11 && xor (andEx c1 m5 m6 m10) m10) * sgnZ (m9 && andEx c1 m5 m6 m10) *
        sgnZ (m8 && m6) * sgnZ (m7 && m5) * sgnZ ((m5 && m6) && k1) *
        (if T = (A && B) then 1 else 0) := by
  decide


/-- **The teleport stage** (records 5 to 11, the two guarded `CNOT`s and the frames): from the AND
state on `W 3, W 4, W 7` up to the frames `k1`, `c1`, the cell is `CCX` on the data after the row
`rowm m9` on the target, the three read sites in `|±>`. -/
theorem and_tail_stage (hW : Function.Injective W) (k1 c1 m5 m6 m7 m8 m9 m10 m11 : Bool)
    (NA : Mat) (h3 : OffWire n (W 3) NA) (h4 : OffWire n (W 4) NA) (h7 : OffWire n (W 7) NA)
    (h2 : OffWire n (W 2) NA) :
    zIf (W 1) (andEb k1 m5 m8 m9 m11) * (zIf (W 0) (andEa k1 m6 m7 m9 m11) *
      (zIf (W 2) (andKz k1 m9 m11) * ((if andEx c1 m5 m6 m10 then wireOp n (W 2) σx else 1) *
        ((if m6 then cxW (W 0) (W 2) else 1) * ((if m5 then cxW (W 1) (W 2) else 1) *
          (xR (W 7) m11 * (zzR (W 2) (W 7) m10 * (xR (W 2) m9 * (xR (W 4) m8 * (xR (W 3) m7 *
            (zzR (W 1) (W 4) m6 * (zzR (W 0) (W 3) m5 *
              (Matrix.diagonal (fun i ↦ andG k1 c1 (bitOf i (W 3)) (bitOf i (W 4))
                  (bitOf i (W 7))) *
                (NA * (wireOp n (W 3) (col 1 1) * (wireOp n (W 4) (col 1 1) *
                  wireOp n (W 7) (col 1 1))))))))))))))))) =
      ((1 / 2 : ℂ) * ((1 / 8) * andSign k1 c1 m5 m6 m7 m8 m9 m10 m11)) •
        (ccxW (W 0) (W 1) (W 2) * ((NA * xD (W 3) m7 * xD (W 4) m8 * xD (W 7) m11) *
          wireOp n (W 2) (rowm m9))) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  have o : ∀ (q k : Fin 9), q ≠ k → ∀ U, OffWire n (W k) (wireOp n (W q) U) :=
    fun q k h U ↦ offWire_wireOp (hne q k h) U
  rw [xR_comm_mul (offWire_zzR (hne 1 3 (by decide)) (hne 4 3 (by decide)) m6),
    zz_read (hne 0 3 (by decide)) _ m5 m7 NA _ h3, ← Matrix.mul_assoc NA (xD (W 3) m7),
    zz_read (hne 1 4 (by decide)) _ m6 m8 (NA * xD (W 3) m7) _ (h4.mul (o 3 4 (by decide) _)),
    ← Matrix.mul_assoc (NA * xD (W 3) m7) (xD (W 4) m8)]
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  rw [t_read0 (W 2) _ (fun i c ↦ by
      simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false]) m9
      (NA * xD (W 3) m7 * xD (W 4) m8) _ ((h2.mul (o 3 2 (by decide) _)).mul (o 4 2 (by decide) _))
      (o 7 2 (by decide) _)]
  simp only [Matrix.mul_smul]
  rw [zz_read (hne 2 7 (by decide)) _ m10 m11 (NA * xD (W 3) m7 * xD (W 4) m8) _
      ((h7.mul (o 3 7 (by decide) _)).mul (o 4 7 (by decide) _)),
    ← Matrix.mul_assoc (NA * xD (W 3) m7 * xD (W 4) m8) (xD (W 7) m11)]
  have hN : OffWire n (W 2) (NA * xD (W 3) m7 * xD (W 4) m8 * xD (W 7) m11) :=
    ((h2.mul (o 3 2 (by decide) _)).mul (o 4 2 (by decide) _)).mul (o 7 2 (by decide) _)
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  rw [cxIf_plus m5 (W 1) (W 2) _ _ _ hN]
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  rw [cxIf_plus m6 (W 0) (W 2) _ _ _ hN]
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  rw [xIf_plus _ (W 2) _ _ _ hN]
  simp only [bitOf_setB, hW.eq_iff, Fin.reduceEq, ite_false, ite_true, decide_bitF]
  rw [zIf_diag, zIf_diag, zIf_diag, ccx_row _ _ _ _ _ hN, ← smul_smul]
  congr 1
  rw [← Matrix.smul_mul, ← diag_const_mul]
  congr 2
  funext i
  generalize bitOf i (W 0) = A
  generalize bitOf i (W 1) = B
  generalize bitOf i (W 2) = T
  have h := congrArg (Int.cast : ℤ → ℂ) (and_point_int k1 c1 m5 m6 m7 m8 m9 m10 m11 A B T)
  push_cast at h
  simp only [andG, andSign, sgn_cast]
  linear_combination (1 / 8 : ℂ) * h

/-- The cell's branch scalar: the preparation's weight, the Hadamard stage's constant, and the
teleport stage's weight and sign. -/
noncomputable def andCw (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) : ℂ :=
  (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ *
      ((Real.sqrt 8 : ℂ))⁻¹))) *
    (andC4 m0 m1 m2 m3 m4 * ((1 / 2 : ℂ) * ((1 / 8) *
      andSign (andK1 m0 m1 m2) (andC1 m0 m1 m3 m4) m5 m6 m7 m8 m9 m10 m11)))

/-- The six sites' readout states of a branch. -/
noncomputable def andAncW (m1 m3 m4 m7 m8 m11 : Bool) : Mat :=
  xD (W 8) m1 * xD (W 5) m3 * xD (W 6) m4 * xD (W 3) m7 * xD (W 4) m8 * xD (W 7) m11

/-- The cell's branch on wire operators: the preparation on clean sites, the twelve readouts, the
two guarded `CNOT`s and the merged frames. -/
noncomputable def andKW (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) : Mat :=
  zIf (W 1) (andEb (andK1 m0 m1 m2) m5 m8 m9 m11) *
    (zIf (W 0) (andEa (andK1 m0 m1 m2) m6 m7 m9 m11) *
      (zIf (W 2) (andKz (andK1 m0 m1 m2) m9 m11) *
        ((if andEx (andC1 m0 m1 m3 m4) m5 m6 m10 then wireOp n (W 2) σx else 1) *
          ((if m6 then cxW (W 0) (W 2) else 1) * ((if m5 then cxW (W 1) (W 2) else 1) *
            (xR (W 7) m11 * (zzR (W 2) (W 7) m10 * (xR (W 2) m9 * (xR (W 4) m8 *
              (xR (W 3) m7 * (zzR (W 1) (W 4) m6 * (zzR (W 0) (W 3) m5 *
                (xR (W 6) m4 * (xR (W 5) m3 * (zzR (W 5) (W 6) m2 * (xR (W 8) m1 *
                  (projHalf (zW (W 8) * zW (W 7) * zW (W 6)) m0 *
                    (wireOp n (W 8) prepY * (wireOp n (W 7) prepY * (wireOp n (W 6) prepY *
                      prepW (W 3) (W 4) (W 5)))))))))))))))))))))

/-- **One branch of the AND cell**: `CCX` on the data after the row `rowm m9` on the target, the
six sites in `|±>`, scaled. -/
theorem and_branch_wire (hW : Function.Injective W) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) :
    andKW W m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 =
      andCw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 •
        (ccxW (W 0) (W 1) (W 2) * (andAncW W m1 m3 m4 m7 m8 m11 * wireOp n (W 2) (rowm m9))) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  have oN : ∀ k : Fin 9, k ≠ 8 → k ≠ 5 → k ≠ 6 →
      OffWire n (W k) (xD (W 8) m1 * xD (W 5) m3 * xD (W 6) m4) := fun k h8 h5 h6 ↦
    ((offWire_wireOp (hne 8 k (Ne.symm h8)) _).mul (offWire_wireOp (hne 5 k (Ne.symm h5)) _)).mul
      (offWire_wireOp (hne 6 k (Ne.symm h6)) _)
  unfold andKW
  rw [and_h_stage W hW, diag_const_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [and_tail_stage W hW _ _ m5 m6 m7 m8 m9 m10 m11 _ (oN 3 (by decide) (by decide) (by decide))
    (oN 4 (by decide) (by decide) (by decide)) (oN 7 (by decide) (by decide) (by decide))
    (oN 2 (by decide) (by decide) (by decide)), smul_smul, smul_smul]
  unfold andCw andAncW
  congr 1
  ring

end cell

end FormalRV.Compile.Passes.Fusion
