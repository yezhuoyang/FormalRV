/-
  FormalRV.PPM.Proofs.GeneralAxisRotation
  ───────────────────────────────────────
  **ONE THEOREM FOR EVERY GATE IN THE CORPUS — the rotation axis becomes a PARAMETER.**

  Every rotation the `.qppm` corpus writes has exactly one shape:

      prepare |Y+> -> anc[0]
      measure D Z anc[0] -> m[0]        -- D a Pauli on the DATA wires
      measure X anc[0]   -> m[1]
      when m[0]: frame D
      when m[1]: frame D

  and the ONLY thing that varies between `nparH`, `probe`, `kickbackCX`, `qubitSwap` and the rest is
  `D` — measured, not assumed: `D ∈ {Z_q, X_q, Z_a X_b}` across all four gadgets, with the `frame`
  line always naming the SAME `D` as the `measure` line.

  `QuarterRotGadget` proves the case `D = Z_q`, which is the `S` gate.  This file replays that proof
  with `D` abstract, so the SAME theorem gives:

  | `D`         | the gate       | used by                        |
  |-------------|----------------|--------------------------------|
  | `Z_q`       | `S`            | every gadget's outer rotations |
  | `X_q`       | `√X`           | `nparH`, `hLayerCollapsed`     |
  | `Z_c X_t`   | CNOT generator | `probe`, `kickbackCX`, `qubitSwap` |

  ## ★ WHAT `D` HAS TO SATISFY, AND NOTHING MORE

  `D` is a self-adjoint involution (an `SAInv`) that commutes with everything on the ancilla wire.
  That is exactly "a Pauli word on wires other than `A`".  No structure beyond that is used — which
  is why `Z_c X_t` works as readily as `Z_q`, and why a three-factor `D` (for `CCX`) would too.

  ## ⚠ THE RESULT IS A ROTATION, NOT A NAMED GATE

  The gadget implements `quarterOf D = e^{-iπ/4 D}` up to global phase.  Naming that as `S`, `√X` or
  a CNOT generator is a SEPARATE, per-axis step — `quarterOf (Z_q) = S_q` is `quarterOf_padZ` below.
  Keeping the two apart is what stops the general theorem from silently assuming its instances.
-/
import FormalRV.PPM.Proofs.QuarterRotGadget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.GeneralAxisRotation

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.PPM.Proofs.QuarterRotGadget

/-! ## §1 THE ROTATION, AS A FUNCTION OF ITS AXIS -/

/-- `e^{-iπ/4 D}` up to global phase — the quarter rotation about the axis `D`. -/
noncomputable def quarterOf (dim : Nat) (D : Square dim) : Square dim :=
  ((1 + I) / 2 : ℂ) • ((1 : Square dim) - I • D)

/-- The correction the artifact writes: `D` once per outcome reading `1`, i.e. `D^{b₀ ⊕ b₁}`. -/
noncomputable def corrOf (dim : Nat) (D : Square dim) (b0 b1 : Bool) : Square dim :=
  if xor b0 b1 then D else 1

/-- The axis the first measurement reads: `D ⊗ Z_A`. -/
noncomputable def axisWith (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : D.op * pad_u dim A σz = pad_u dim A σz * D.op) : SAInv dim :=
  SAInv.mulComm D (padZ dim A hA) hDA

/-- ★ `quarterOf` at the `Z` axis IS the `S` gate — the bridge back to `QuarterRotGadget`. -/
theorem quarterOf_padZ (dim Q : Nat) (hQ : Q < dim) :
    quarterOf dim (pad_u dim Q σz) = pad_u dim Q sMatrix2 := by
  have h := padded_pair_neg dim Q hQ
  have hne : ((1 : ℂ) - I) ≠ 0 := by
    intro hz
    have : (1 : ℝ) = 0 := by
      have := congrArg Complex.re hz
      simpa using this
    exact absurd this one_ne_zero
  rw [quarterOf]
  have hkey : ((1 : ℂ) - I) • (((1 + I) / 2 : ℂ) • ((1 : Square dim) - I • pad_u dim Q σz))
      = ((1 : ℂ) - I) • pad_u dim Q sMatrix2 := by
    rw [smul_smul]
    have hc : ((1 : ℂ) - I) * ((1 + I) / 2) = 1 := by
      have hI := Complex.I_mul_I
      field_simp
      linear_combination -hI
    rw [hc, one_smul, ← h]
    module
  exact smul_right_injective _ hne hkey

/-! ## §2 THE TWO PAIRINGS, AT A GENERAL AXIS -/

theorem quarter_pair_neg (dim : Nat) (D : Square dim) :
    (1 : Square dim) + (-I : ℂ) • D = ((1 - I) : ℂ) • quarterOf dim D := by
  rw [quarterOf, smul_smul]
  have hc : ((1 : ℂ) - I) * ((1 + I) / 2) = 1 := by
    have hI := Complex.I_mul_I
    field_simp
    linear_combination -hI
  rw [hc, one_smul]
  module

theorem quarter_pair_pos (dim : Nat) (D : Square dim) (hD : D * D = 1) :
    D * ((1 : Square dim) + (I : ℂ) • D) = ((1 + I) : ℂ) • quarterOf dim D := by
  rw [quarterOf, smul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hD]
  have hc : ((1 : ℂ) + I) * ((1 + I) / 2) = I := by
    have hI := Complex.I_mul_I
    field_simp
    linear_combination hI
  rw [hc, smul_sub, smul_smul, Complex.I_mul_I]
  module

#print axioms quarterOf_padZ
#print axioms quarter_pair_neg
#print axioms quarter_pair_pos


/-! ## §3 ★★★★★ **THE ANCILLA ALGEBRA, WITH THE DATA AXIS ABSTRACT**

★ `QuarterRotLift.padX_z_padY` proves this for `D = Z_Q`, and its proof uses the data operator ONLY
through a commutation.  Replayed here with `D` abstract; the `±i` comes from `projX_z_projY`, which
is a pure 2×2 fact about the ANCILLA and never mentions the data wires at all. -/

theorem axis_x_z_y (dim A : Nat) (hA : A < dim) (D : Square dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D * pad_u dim A M = pad_u dim A M * D) (b : Bool) :
    pad_u dim A (projXb b) * (D * pad_u dim A σz) * pad_u dim A projYplus
      = (if b then I else -I) • (D * pad_u dim A (projXb b * projYplus)) := by
  have hcomm : pad_u dim A (projXb b) * D = D * pad_u dim A (projXb b) := (hDA _).symm
  calc pad_u dim A (projXb b) * (D * pad_u dim A σz) * pad_u dim A projYplus
      = (pad_u dim A (projXb b) * D) * (pad_u dim A σz * pad_u dim A projYplus) := by
        simp only [Matrix.mul_assoc]
    _ = D * (pad_u dim A (projXb b) * (pad_u dim A σz * pad_u dim A projYplus)) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = D * pad_u dim A (projXb b * σz * projYplus) := by
        rw [pad_u_mul_pad_u, pad_u_mul_pad_u, Matrix.mul_assoc]
    _ = D * pad_u dim A ((if b then I else -I) • (projXb b * projYplus)) := by
        rw [projX_z_projY]
    _ = (if b then I else -I) • (D * pad_u dim A (projXb b * projYplus)) := by
        rw [pad_u_smul, Matrix.mul_smul]

/-! ## §4 ★★★★★★ **THE BRANCH, BEFORE THE CORRECTION — at a general axis** -/

theorem gen_branch_pre (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) :
    (padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0
        * (padY dim A hA).proj false
      = (1 / 2 : ℂ) • (((1 : Square dim) + (zzSign b0 * ancScalar b1) • D.op)
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  have hzz : (axisWith dim A hA D (hDA σz)).proj b0
      = (1 / 2 : ℂ) • ((1 : Square dim) + zzSign b0 • (D.op * pad_u dim A σz)) := by
    cases b0
    · show (1 / 2 : ℂ) • ((1 : Square dim) + D.op * pad_u dim A σz) = _
      rw [zzSign, if_neg (by decide), one_smul]
    · show (1 / 2 : ℂ) • ((1 : Square dim) + -(D.op * pad_u dim A σz)) = _
      rw [zzSign, if_pos (by decide), neg_one_smul]
  have hkey : (padX dim A hA).proj b1 * (D.op * pad_u dim A σz) * (padY dim A hA).proj false
      = ancScalar b1 • (D.op * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
    have h := axis_x_z_y dim A hA D.op hDA b1
    rw [← pad_u_mul_pad_u] at h
    rw [padXb_eq dim A hA b1, padY0_eq dim A hA] at h
    rw [ancScalar]
    exact h
  rw [hzz]
  calc (padX dim A hA).proj b1
          * ((1 / 2 : ℂ) • ((1 : Square dim) + zzSign b0 • (D.op * pad_u dim A σz)))
          * (padY dim A hA).proj false
      = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padY dim A hA).proj false
          + zzSign b0 • ((padX dim A hA).proj b1 * (D.op * pad_u dim A σz)
              * (padY dim A hA).proj false)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padY dim A hA).proj false
          + (zzSign b0 * ancScalar b1) • (D.op
              * ((padX dim A hA).proj b1 * (padY dim A hA).proj false))) := by
        rw [hkey, smul_smul]
    _ = _ := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

/-! ## §5 ★★★★★★ **THE FOUR BRANCHES AGREE — `quarterOf D` ON EVERY ONE** -/

theorem gen_branch_op (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) :
    corrOf dim D.op b0 b1 * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0
        * (padY dim A hA).proj false)
      = branchScalar b0 b1 • (quarterOf dim D.op
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  rw [gen_branch_pre dim A hA D hDA b0 b1]
  cases b0 <;> cases b1
  · show (1 : Square dim)
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((1 : ℂ) * (-I : ℂ)) • D.op)
            * ((padX dim A hA).proj false * (padY dim A hA).proj false)))
      = ((1 - I) / 2 : ℂ) • (quarterOf dim D.op
            * ((padX dim A hA).proj false * (padY dim A hA).proj false))
    rw [Matrix.one_mul, show ((1 : ℂ) * (-I : ℂ)) = (-I : ℂ) from by ring,
        quarter_pair_neg dim D.op, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · show D.op
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((1 : ℂ) * (I : ℂ)) • D.op)
            * ((padX dim A hA).proj true * (padY dim A hA).proj false)))
      = ((1 + I) / 2 : ℂ) • (quarterOf dim D.op
            * ((padX dim A hA).proj true * (padY dim A hA).proj false))
    rw [show ((1 : ℂ) * (I : ℂ)) = (I : ℂ) from by ring, Matrix.mul_smul, ← Matrix.mul_assoc,
        quarter_pair_pos dim D.op D.invol, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · show D.op
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((-1 : ℂ) * (-I : ℂ)) • D.op)
            * ((padX dim A hA).proj false * (padY dim A hA).proj false)))
      = ((1 + I) / 2 : ℂ) • (quarterOf dim D.op
            * ((padX dim A hA).proj false * (padY dim A hA).proj false))
    rw [show ((-1 : ℂ) * (-I : ℂ)) = (I : ℂ) from by ring, Matrix.mul_smul, ← Matrix.mul_assoc,
        quarter_pair_pos dim D.op D.invol, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · show (1 : Square dim)
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((-1 : ℂ) * (I : ℂ)) • D.op)
            * ((padX dim A hA).proj true * (padY dim A hA).proj false)))
      = ((1 - I) / 2 : ℂ) • (quarterOf dim D.op
            * ((padX dim A hA).proj true * (padY dim A hA).proj false))
    rw [Matrix.one_mul, show ((-1 : ℂ) * (I : ℂ)) = (-I : ℂ) from by ring,
        quarter_pair_neg dim D.op, Matrix.smul_mul, smul_smul]
    congr 1
    ring

#print axioms axis_x_z_y
#print axioms gen_branch_pre
#print axioms gen_branch_op


/-! ## §6 ★★★★★★ **THE THREE AXES THE CORPUS ACTUALLY USES**

★★★ This is the payoff.  `gen_branch_op` is one theorem; §6 instantiates it at the three `D` values
that appear in `10_DJ.qppm`, so `S`, `√X` and the CNOT generator are three READINGS of one proof
rather than three developments.

⚠ THE COMMUTATION IS THE ONLY SIDE CONDITION, AND IT IS PURE WIRE-DISJOINTNESS.  A one-factor axis
needs `Q ≠ A`; a two-factor axis needs `a ≠ A` and `b ≠ A`.  A three-factor axis (which is what a
`CCX` generator would be) would need three, by the same lemma applied once more. -/

/-- A one-wire axis commutes with the ancilla. -/
theorem axis1_comm (dim Q A : Nat) (hQA : Q ≠ A) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim Q P * pad_u dim A M = pad_u dim A M * pad_u dim Q P :=
  fun M => pad_u_disjoint_comm' dim Q A P M hQA

/-- A two-wire axis commutes with the ancilla. -/
theorem axis2_comm (dim a b A : Nat) (haA : a ≠ A) (hbA : b ≠ A)
    (P R : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (pad_u dim a P * pad_u dim b R) * pad_u dim A M
        = pad_u dim A M * (pad_u dim a P * pad_u dim b R) := by
  intro M
  rw [Matrix.mul_assoc, pad_u_disjoint_comm' dim b A R M hbA, ← Matrix.mul_assoc,
      pad_u_disjoint_comm' dim a A P M haA, Matrix.mul_assoc]

/-- Conjugating the axis conjugates the rotation. -/
theorem quarterOf_conj (dim : Nat) (D U : Square dim) (hU : U * U = 1) :
    quarterOf dim (U * D * U) = U * quarterOf dim D * U := by
  rw [quarterOf, quarterOf, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]

/-- `H Z H = X` — the one 2×2 fact behind the `X`-axis instance. -/
theorem hzh_eq_x : hMatrix * σz * hMatrix = σx := by
  have h2p : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    have hr : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix, σz, σx, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    first
      | rfl
      | ring
      | linear_combination h2p / 4
      | linear_combination -h2p / 4
      | linear_combination h2p / 2

/-- ★★★ **`quarterOf` AT THE `X` AXIS IS `√X`** — and `√X` is `H S H`, which is precisely the middle
factor of `QuarterRotGadget.euler_ZXZ`.  So the `H` gate is reachable from this file's theorem at
`D = X_q`, composed with two instances at `D = Z_q`.

★ Proved by CONJUGATION, not by entry algebra: `X = H Z H`, so the `X`-axis rotation is the
`Z`-axis one conjugated by `H` — the same move the LOWERING makes (`ToCirc.fromZBasis .x = H w`). -/
theorem quarterOf_padX (dim Q : Nat) (hQ : Q < dim) :
    quarterOf dim (pad_u dim Q σx) = pad_u dim Q sxMatrix2 := by
  have hx : pad_u dim Q σx
      = pad_u dim Q hMatrix * pad_u dim Q σz * pad_u dim Q hMatrix := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, hzh_eq_x]
  rw [hx, quarterOf_conj dim _ _ (MeasPChannel.padH_sq dim Q hQ), quarterOf_padZ dim Q hQ,
      pad_u_mul_pad_u, pad_u_mul_pad_u]
  rfl

/-! ### §6a THE `S` GATE — `D = Z_q` -/

theorem branch_op_S (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b0 b1 : Bool) :
    corrOf dim (padZ dim Q hQ).op b0 b1
        * ((padX dim A hA).proj b1
            * (axisWith dim A hA (padZ dim Q hQ) (axis1_comm dim Q A hQA σz σz)).proj b0
            * (padY dim A hA).proj false)
      = branchScalar b0 b1 • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  rw [← quarterOf_padZ dim Q hQ]
  exact gen_branch_op dim A hA (padZ dim Q hQ) (axis1_comm dim Q A hQA σz) b0 b1

/-! ### §6b THE `√X` GATE — `D = X_q`, the middle rotation of every `H` -/

theorem branch_op_sqrtX (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) :
    corrOf dim (padX dim Q hQ).op b0 b1
        * ((padX dim A hA).proj b1
            * (axisWith dim A hA (padX dim Q hQ) (axis1_comm dim Q A hQA σx σz)).proj b0
            * (padY dim A hA).proj false)
      = branchScalar b0 b1 • (pad_u dim Q sxMatrix2
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  rw [← quarterOf_padX dim Q hQ]
  exact gen_branch_op dim A hA (padX dim Q hQ) (axis1_comm dim Q A hQA σx) b0 b1

/-! ### §6c THE `CNOT` GENERATOR — `D = Z_c X_t`, the two-wire axis

★★★ THIS IS THE ONE THAT ANSWERS "WHAT ABOUT CX".  `probe`, `kickbackCX` and `qubitSwap` all open
with `measure Z q[c] X q[t] Z anc[0]` / `frame Z q[c] X q[t]`, which is this axis exactly.  The
theorem is the SAME theorem — only `D` changed, and the commutation cost one extra `pad_u`
disjointness. -/

theorem branch_op_cnotGen (dim c t A : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (hA : A < dim) (hcA : c ≠ A) (htA : t ≠ A) (b0 b1 : Bool) :
    corrOf dim (padZX dim c t hc ht hct).op b0 b1
        * ((padX dim A hA).proj b1
            * (axisWith dim A hA (padZX dim c t hc ht hct)
                (axis2_comm dim c t A hcA htA σz σx σz)).proj b0
            * (padY dim A hA).proj false)
      = branchScalar b0 b1 • (quarterOf dim (padZX dim c t hc ht hct).op
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) :=
  gen_branch_op dim A hA (padZX dim c t hc ht hct) (axis2_comm dim c t A hcA htA σz σx) b0 b1

#print axioms quarterOf_padX
#print axioms branch_op_S
#print axioms branch_op_sqrtX
#print axioms branch_op_cnotGen


/-! ## §7 ★★★★★★ **THE CHANNEL, AT A GENERAL AXIS — every gate, branch-free**

★★★ §5 is an identity between OPERATORS, one outcome branch at a time.  §7 sums the four and states
the result with NO outcome in it, at an ARBITRARY axis:

    Σ_{b₀,b₁} genBranchTerm b₀ b₁ σ  =  quarterOf D · dephaseX_A σ · (quarterOf D)†

`QuarterRotGadget` §11 is the case `D = Z_q`.  This is every gate in the corpus at once — `S`,
`√X`, the `CNOT` generator, and any Pauli word a future gadget names. -/

theorem corrOf_herm (dim : Nat) (D : SAInv dim) (b0 b1 : Bool) :
    (corrOf dim D.op b0 b1)ᴴ = corrOf dim D.op b0 b1 := by
  rw [corrOf]
  split
  · exact D.herm
  · exact Matrix.conjTranspose_one

/-- ★★★★ **THE BRANCH ON A STATE** — the `Y`-invariant is spent on the left and restored on the
right, exactly as in the `Z` case. -/
theorem gen_branch_kraus (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) :
    corrOf dim D.op b0 b1
        * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0 * σ)
      = branchScalar b0 b1 • (quarterOf dim D.op * ((padX dim A hA).proj b1 * σ)) := by
  calc corrOf dim D.op b0 b1
          * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0 * σ)
      = corrOf dim D.op b0 b1
          * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0
              * ((padY dim A hA).proj false * σ)) := by
        conv_lhs => rw [← hY]
    _ = (corrOf dim D.op b0 b1
          * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0
              * (padY dim A hA).proj false)) * σ := by
        simp only [Matrix.mul_assoc]
    _ = (branchScalar b0 b1 • (quarterOf dim D.op
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false))) * σ := by
        rw [gen_branch_op dim A hA D hDA b0 b1]
    _ = branchScalar b0 b1 • (quarterOf dim D.op
          * ((padX dim A hA).proj b1 * ((padY dim A hA).proj false * σ))) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = branchScalar b0 b1 • (quarterOf dim D.op * ((padX dim A hA).proj b1 * σ)) := by
        rw [hY]

/-- One outcome branch as a complete Kraus map, at a general axis. -/
noncomputable def genBranchTerm (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) (σ : DensityMat dim) : DensityMat dim :=
  (corrOf dim D.op b0 b1
      * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0))
    * σ
    * (corrOf dim D.op b0 b1
      * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0))ᴴ

theorem gen_branch_term (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) (hσ : σᴴ = σ) :
    genBranchTerm dim A hA D hDA b0 b1 σ
      = (1 / 2 : ℂ) • (quarterOf dim D.op
          * ((padX dim A hA).proj b1 * σ * (padX dim A hA).proj b1)
          * (quarterOf dim D.op)ᴴ) := by
  set K := corrOf dim D.op b0 b1
      * ((padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0) with hKdef
  set S := quarterOf dim D.op with hSdef
  set P := (padX dim A hA).proj b1 with hPdef
  have hL : K * σ = branchScalar b0 b1 • (S * (P * σ)) := by
    rw [hKdef, Matrix.mul_assoc]
    exact gen_branch_kraus dim A hA D hDA b0 b1 σ hY
  have hadj : (K * σ)ᴴ = σ * Kᴴ := by rw [Matrix.conjTranspose_mul, hσ]
  have hPh : Pᴴ = P := by rw [hPdef]; exact SAInv.proj_herm _ _
  calc genBranchTerm dim A hA D hDA b0 b1 σ
      = K * (σ * Kᴴ) := by rw [genBranchTerm, ← hKdef, Matrix.mul_assoc]
    _ = K * ((K * σ)ᴴ) := by rw [hadj]
    _ = K * ((branchScalar b0 b1 • (S * (P * σ)))ᴴ) := by rw [hL]
    _ = star (branchScalar b0 b1) • (K * (σ * P * Sᴴ)) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hσ, hPh, Matrix.mul_smul]
    _ = star (branchScalar b0 b1) • ((K * σ) * P * Sᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = star (branchScalar b0 b1) • ((branchScalar b0 b1 • (S * (P * σ))) * P * Sᴴ) := by
        rw [hL]
    _ = (branchScalar b0 b1 * star (branchScalar b0 b1)) • (S * (P * σ * P) * Sᴴ) := by
        simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm]
    _ = (1 / 2 : ℂ) • (S * (P * σ * P) * Sᴴ) := by rw [branchScalar_normSq]

/-- ★★★★★★ **EVERY GATE IN THE CORPUS, BRANCH-FREE.**  The whole four-way outcome sum on the left;
no `b₀`, no `b₁`, no `branchScalar`, no correction on the right. -/
theorem gen_four_branch_sum (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) (hσ : σᴴ = σ) :
    (genBranchTerm dim A hA D hDA false false σ + genBranchTerm dim A hA D hDA true false σ)
      + (genBranchTerm dim A hA D hDA false true σ + genBranchTerm dim A hA D hDA true true σ)
      = quarterOf dim D.op * dephaseX dim A hA σ * (quarterOf dim D.op)ᴴ := by
  rw [gen_branch_term dim A hA D hDA false false σ hY hσ,
      gen_branch_term dim A hA D hDA true  false σ hY hσ,
      gen_branch_term dim A hA D hDA false true  σ hY hσ,
      gen_branch_term dim A hA D hDA true  true  σ hY hσ,
      dephaseX]
  rw [Matrix.mul_add, Matrix.add_mul]
  module

#print axioms gen_branch_kraus
#print axioms gen_branch_term
#print axioms gen_four_branch_sum


/-! ## §8 ★★★★★★★ **THREE ROTATIONS MAKE A `CNOT` — exactly, with no residual phase**

★★★ `probe`, `kickbackCX` and `qubitSwap` all have the same body: a rotation about `Z_c X_t`, then
one about `Z_c` FOLLOWED BY AN EXTRA `frame Z q[c]`, then one about `X_t` FOLLOWED BY an extra
`frame X q[t]`.  §8 proves that product is `CNOT` — on the nose, not up to phase.

★ WHAT THE EXTRA FRAME IS FOR.  `D · quarterOf D = -i · quarterOf (-D)`: multiplying a rotation by
its own axis INVERTS it.  So the two trailing frames turn rotations two and three into their
inverses, and the identity being used is the standard
`CX = e^{-iπ/4 Z⊗X} e^{iπ/4 Z} e^{iπ/4 X}` — with the `.qppm` spelling the inverses as frames
because a PPM machine has no inverse-rotation instruction.

⚠ THE TWO `-i` FACTORS MULTIPLY TO `-1`, AND THAT IS WHAT CANCELS the `-(1+i)` the expansion
produces.  A development that dropped "global" phases would have no way to see that they cancel, and
would report `CNOT` up to an unknown phase — which is NOT good enough under a control. -/

/-- The extra `frame` inverts the rotation. -/
theorem frame_inverts (dim : Nat) (D : Square dim) (hD : D * D = 1) :
    D * quarterOf dim D = ((1 - I) / 2 : ℂ) • ((1 : Square dim) + I • D) := by
  rw [quarterOf, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hD]
  rw [smul_sub, smul_add, smul_smul, smul_smul]
  have hc1 : ((1 + I) / 2 : ℂ) * I = -((1 - I) / 2 : ℂ) := by
    have hI := Complex.I_mul_I
    linear_combination hI / 2
  have hc2 : ((1 - I) / 2 : ℂ) * I = ((1 + I) / 2 : ℂ) := by
    have hI := Complex.I_mul_I
    linear_combination -hI / 2
  rw [hc1, hc2, neg_smul, sub_neg_eq_add]
  abel

/-- Two commuting involutions multiply to an involution. -/
theorem invol_mul (dim : Nat) (Zc Xt : Square dim)
    (hZ : Zc * Zc = 1) (hX : Xt * Xt = 1) (hcomm : Zc * Xt = Xt * Zc) :
    (Zc * Xt) * (Zc * Xt) = 1 := by
  calc (Zc * Xt) * (Zc * Xt) = Zc * ((Xt * Zc) * Xt) := by simp only [Matrix.mul_assoc]
    _ = Zc * ((Zc * Xt) * Xt) := by rw [← hcomm]
    _ = (Zc * Zc) * (Xt * Xt) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hZ, hX, Matrix.one_mul]

/-- ★★★★★★ **THE ALGEBRA.**  Two inverted rotations and one forward one give `(1 + Z + X - ZX)/2`,
which is exactly `P₀ ⊗ I + P₁ ⊗ X`. -/
theorem cnot_algebra (dim : Nat) (Zc Xt : Square dim)
    (hZ : Zc * Zc = 1) (hX : Xt * Xt = 1) (hcomm : Zc * Xt = Xt * Zc) :
    (Xt * quarterOf dim Xt) * ((Zc * quarterOf dim Zc) * quarterOf dim (Zc * Xt))
      = (1 / 2 : ℂ) • ((1 : Square dim) + Zc + Xt - Zc * Xt) := by
  have hZX : (Zc * Xt) * (Zc * Xt) = 1 := invol_mul dim Zc Xt hZ hX hcomm
  rw [frame_inverts dim Xt hX, frame_inverts dim Zc hZ, quarterOf]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc : ((1 + I) / 2 : ℂ) * ((1 - I) / 2 : ℂ) * ((1 - I) / 2 : ℂ)
      = ((1 - I) / 4 : ℂ) := by
    have h1 : ((1 : ℂ) + I) * (1 - I) = 2 := by
      have hI := Complex.I_mul_I
      linear_combination -hI
    rw [show ((1 + I) / 2 : ℂ) * ((1 - I) / 2 : ℂ) * ((1 - I) / 2 : ℂ)
        = (((1 : ℂ) + I) * ((1 : ℂ) - I)) * ((1 : ℂ) - I) / 8 from by ring, h1]
    ring
  rw [hsc]
  have hmat : ((1 : Square dim) + I • Xt)
        * (((1 : Square dim) + I • Zc) * ((1 : Square dim) - I • (Zc * Xt)))
      = ((1 + I) : ℂ) • ((1 : Square dim) + Zc + Xt - Zc * Xt) := by
    have hXZ : Xt * Zc = Zc * Xt := hcomm.symm
    have h1 : Zc * (Zc * Xt) = Xt := by
      rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
    have h2 : Xt * (Zc * Xt) = Zc := by
      rw [← Matrix.mul_assoc, hXZ, Matrix.mul_assoc, hX, Matrix.mul_one]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
               Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
               Matrix.mul_assoc]
    rw [hXZ, h1, h2, hX]
    simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, mul_neg_one, mul_one,
               neg_smul, one_smul]
    module
  rw [hmat, smul_smul]
  congr 1
  have hI := Complex.I_mul_I
  linear_combination -hI / 4

#print axioms frame_inverts
#print axioms cnot_algebra

end FormalRV.PPM.Proofs.GeneralAxisRotation
