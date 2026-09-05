/-
  FormalRV.QParamPPM.MeasureResetCore
  ───────────────────────────────────
  **★★★★★★ THE `mz` GADGET'S CHANNEL — measure-and-reset, at general `dim` and general wires.**

  `10_DJ.qppm` (and `01_primer.qppm`) ship

      gadget mz(q0, cb):
        measure Z q[q0] -> c[cb]
        when c[cb]:
          frame X q[q0]

  whose spec is `ensures {{ |0⟩_q[q0] }}` — the WRITER arm.  This file proves the channel fact that
  makes it true, and it is the smallest genuinely-measuring gadget in the corpus: ONE ladder rung,
  ONE measurement, ONE correction.  No `|Y+⟩`, no four branches, no `S`.

  ## ★★ THE ARGUMENT, AND IT IS A SUPPORT ARGUMENT — NOT A BRANCH ENUMERATION

  Write `L = CNOT(q,a)`.  The compiled body is `L ; meas a (X c) ; L ; meas c (X q)`.

  | step | what it does to the SUPPORT |
  |---|---|
  | `L` on a state clean at `a` | lands in the CORRELATED subspace `a = q` (`cnot_conj_proj0`) |
  | `meas a` | splits it into `q=a=1` and `q=a=0`, writing `c` on the first |
  | `L` again | restores `a` to `\|0⟩` on both (`L` is an involution) |
  | `meas c` | selects: `c=1` gets `X_q` and lands at `q=0`; `c=0` is already `q=0` |

  ⇒ both branches end supported on `|0⟩_q`, which is exactly `satisfiesWriter`.

  ★★ **THE BRANCHES ARE COLLAPSED HERE, ONCE, AND THE RESULT IS A SUPPORT STATEMENT** — an object a
  caller composes with, never re-expands.  That is the encapsulation discipline: the two outcome
  branches are an implementation detail of `mz`, invisible above it.

  ⚠ `a` AND `c` MUST START CLEAN, and that is not decoration: on a dirty `c` the final conditional
  fires on stale data and the reset FLIPS a correct answer.  The spec language supplies it — an
  `assumes` pins every wire it does not name to `|0⟩` — so the hypothesis is discharged, not
  assumed away.
-/
import FormalRV.QParamPPM.LadderConjugation
import FormalRV.Core.DensitySem

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.MeasureResetCore

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.LadderConjugation
open Matrix

/-! ## §1 SUPPORT -/

/-- **`σ` LIVES IN `|b⟩` AT WIRE `k`.**  ⚠ Stated as the projector FIXING `σ`, which is exactly
`satisfiesWriter`'s shape — so the final result is the obligation's own predicate, not a
paraphrase. -/
def SuppAt (dim k : Nat) (b : Bool) (σ : DensityMat dim) : Prop :=
  BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b = σ

/-- ★ Support is preserved by anything that commutes with the projector. -/
theorem suppAt_conj {dim k : Nat} {b : Bool} {σ : DensityMat dim} (U : Square dim)
    (hU : U * BaseUCom.proj k dim b = BaseUCom.proj k dim b * U)
    (h : SuppAt dim k b σ) : SuppAt dim k b (U * σ * Uᴴ) := by
  have hH : (BaseUCom.proj k dim b)ᴴ = BaseUCom.proj k dim b :=
    BaseUCom.proj_conjTranspose k dim b
  show BaseUCom.proj k dim b * (U * σ * Uᴴ) * BaseUCom.proj k dim b = _
  calc BaseUCom.proj k dim b * (U * σ * Uᴴ) * BaseUCom.proj k dim b
      = BaseUCom.proj k dim b * (U * σ * Uᴴ) * (BaseUCom.proj k dim b)ᴴ := by rw [hH]
    _ = U * (BaseUCom.proj k dim b * σ * (BaseUCom.proj k dim b)ᴴ) * Uᴴ :=
        conj_comm_step _ U hU.symm σ
    _ = U * σ * Uᴴ := by rw [hH, h]

/-! ## §2 ★★★★★ THE CORRELATION PROJECTOR — where the ladder rung lands -/

/-- `|00⟩⟨00| + |11⟩⟨11|` across wires `q` and `a`: the subspace where `a` agrees with `q`. -/
noncomputable def Corr (dim q a : Nat) : Square dim :=
  BaseUCom.proj q dim false * BaseUCom.proj a dim false
    + BaseUCom.proj q dim true * BaseUCom.proj a dim true

/-- ★★★★★★ **THE LADDER RUNG TAKES `|0⟩_a` TO THE CORRELATED SUBSPACE.**

`CNOT(q,a) · P^a_0 · CNOT(q,a) = Corr q a`.  ⚠ This is the whole reason a `measure Z q -> c` is a
measurement OF `q`: the ancilla is not measured for its own sake, it is measured because the rung
has made it a copy. -/
theorem cnot_conj_proj0 (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a) :
    ueval_cnot dim q a * BaseUCom.proj a dim false * ueval_cnot dim q a = Corr dim q a := by
  have hcomm : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim q A * pad_u dim a B = pad_u dim a B * pad_u dim q A :=
    fun A B => pad_u_disjoint_comm dim q a A B hq ha hqa
  show (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx) * pad_u dim a proj0
        * (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)
      = pad_u dim q proj0 * pad_u dim a proj0 + pad_u dim q proj1 * pad_u dim a proj1
  exact ctrl_conj_targetProj (R := Square dim) _ _ _ _ _
    (by rw [pad_u_mul_pad_u, proj0_mul_proj0])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj1])
    (by rw [pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero])
    (by rw [pad_u_mul_pad_u, pad_u_mul_pad_u,
            show σx * (proj0 * σx) = proj1 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]])
    (hcomm proj0 proj0) (hcomm proj1 proj0) (hcomm proj0 σx) (hcomm proj1 σx)

/-- ★★★★★ **SUPPORT TRANSPORT ALONG THE RUNG.**  A state clean at `a` lands, after the rung, in the
correlated subspace.  ★ `CNOT` is an involution, so inserting `L·L = 1` moves the projector across
without any further hypothesis. -/
theorem corr_of_cleanAt (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a)
    (σ : DensityMat dim) (h : SuppAt dim a false σ) :
    Corr dim q a * (ueval_cnot dim q a * σ * ueval_cnot dim q a) * Corr dim q a
      = ueval_cnot dim q a * σ * ueval_cnot dim q a := by
  have hinv := cnot_involutive dim q a hq ha hqa
  rw [← cnot_conj_proj0 dim q a hq ha hqa]
  calc (ueval_cnot dim q a * BaseUCom.proj a dim false * ueval_cnot dim q a)
        * (ueval_cnot dim q a * σ * ueval_cnot dim q a)
        * (ueval_cnot dim q a * BaseUCom.proj a dim false * ueval_cnot dim q a)
      = ueval_cnot dim q a * BaseUCom.proj a dim false
          * (ueval_cnot dim q a * ueval_cnot dim q a) * σ
          * (ueval_cnot dim q a * ueval_cnot dim q a)
          * BaseUCom.proj a dim false * ueval_cnot dim q a := by
        simp only [Matrix.mul_assoc]
    _ = ueval_cnot dim q a * (BaseUCom.proj a dim false * σ * BaseUCom.proj a dim false)
          * ueval_cnot dim q a := by
        rw [hinv]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = ueval_cnot dim q a * σ * ueval_cnot dim q a := by rw [h]

/-! ## §3 SUPPORT ALGEBRA — the four facts the branch collapse needs -/

theorem proj_mul_proj_self (dim k : Nat) (b : Bool) :
    BaseUCom.proj k dim b * BaseUCom.proj k dim b = BaseUCom.proj k dim b := by
  show pad_u dim k (BaseUCom.bool_to_matrix b) * pad_u dim k (BaseUCom.bool_to_matrix b) = _
  rw [pad_u_mul_pad_u]
  congr 1
  cases b
  · exact proj0_mul_proj0
  · exact proj1_mul_proj1

theorem proj_mul_proj_ne (dim k : Nat) (b : Bool) :
    BaseUCom.proj k dim (!b) * BaseUCom.proj k dim b = 0 := by
  show pad_u dim k (BaseUCom.bool_to_matrix (!b)) * pad_u dim k (BaseUCom.bool_to_matrix b) = _
  rw [pad_u_mul_pad_u]
  cases b
  · rw [show BaseUCom.bool_to_matrix (!false) * BaseUCom.bool_to_matrix false
          = proj1 * proj0 from rfl, proj1_mul_proj0, pad_u_zero]
  · rw [show BaseUCom.bool_to_matrix (!true) * BaseUCom.bool_to_matrix true
          = proj0 * proj1 from rfl, proj0_mul_proj1, pad_u_zero]

/-- ★ Anything squeezed by `P^k_b` lives there. -/
theorem suppAt_of_proj (dim k : Nat) (b : Bool) (σ : DensityMat dim) :
    SuppAt dim k b (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b) := by
  show BaseUCom.proj k dim b * _ * BaseUCom.proj k dim b = _
  calc BaseUCom.proj k dim b * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b)
          * BaseUCom.proj k dim b
      = (BaseUCom.proj k dim b * BaseUCom.proj k dim b) * σ
          * (BaseUCom.proj k dim b * BaseUCom.proj k dim b) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [proj_mul_proj_self]

/-- ★ `SuppAt` IS the "squeeze does nothing" equation — the `keep` half of a conditional, named so
a caller can `rw` with it. -/
theorem suppAt_keep {dim k : Nat} {b : Bool} {σ : DensityMat dim} (h : SuppAt dim k b σ) :
    BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b = σ := h

/-- ★★★ **THE OTHER BRANCH IS ANNIHILATED** — this is what makes a `when` fire exactly once. -/
theorem suppAt_kill {dim k : Nat} {b : Bool} {σ : DensityMat dim} (h : SuppAt dim k b σ) :
    BaseUCom.proj k dim (!b) * σ * BaseUCom.proj k dim (!b) = 0 := by
  conv_lhs => rw [← h]
  calc BaseUCom.proj k dim (!b) * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b)
          * BaseUCom.proj k dim (!b)
      = (BaseUCom.proj k dim (!b) * BaseUCom.proj k dim b) * σ
          * (BaseUCom.proj k dim b * BaseUCom.proj k dim (!b)) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [proj_mul_proj_ne]
        simp

/-- ★ `suppAt_kill` with the Boolean already evaluated — same unifier trap as `suppAt_flip_ft`. -/
theorem suppAt_kill_ft {dim k : Nat} {σ : DensityMat dim} (h : SuppAt dim k false σ) :
    BaseUCom.proj k dim true * σ * BaseUCom.proj k dim true = 0 :=
  suppAt_kill (b := false) h

theorem suppAt_kill_tf {dim k : Nat} {σ : DensityMat dim} (h : SuppAt dim k true σ) :
    BaseUCom.proj k dim false * σ * BaseUCom.proj k dim false = 0 :=
  suppAt_kill (b := true) h

/-- ★ Support adds. -/
theorem suppAt_add {dim k : Nat} {b : Bool} {σ τ : DensityMat dim}
    (hσ : SuppAt dim k b σ) (hτ : SuppAt dim k b τ) : SuppAt dim k b (σ + τ) := by
  show _ * (σ + τ) * _ = _
  rw [Matrix.mul_add, Matrix.add_mul, hσ, hτ]

theorem suppAt_zero {dim k : Nat} {b : Bool} : SuppAt dim k b (0 : DensityMat dim) := by
  show _ * (0 : DensityMat dim) * _ = _
  simp

/-- ★★★ **`X` MOVES THE SUPPORT TO THE OTHER BRANCH** — the correction, in one line. -/
theorem suppAt_flip {dim k : Nat} {b : Bool} {σ : DensityMat dim} (hk : k < dim)
    (h : SuppAt dim k b σ) :
    SuppAt dim k (!b) (pad_u dim k σx * σ * pad_u dim k σx) := by
  -- ⚠ BOTH DIRECTIONS ARE STATED.  Deriving the second from the first needs `!!b = b`, and the
  --   rewrite then fires on the wrong occurrence; two `have`s cost less than that fight.
  have hx1 : BaseUCom.proj k dim (!b) * pad_u dim k σx
      = pad_u dim k σx * BaseUCom.proj k dim b := by
    show pad_u dim k (BaseUCom.bool_to_matrix (!b)) * pad_u dim k σx
        = pad_u dim k σx * pad_u dim k (BaseUCom.bool_to_matrix b)
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two])
  have hx2 : pad_u dim k σx * BaseUCom.proj k dim (!b)
      = BaseUCom.proj k dim b * pad_u dim k σx := by
    show pad_u dim k σx * pad_u dim k (BaseUCom.bool_to_matrix (!b))
        = pad_u dim k (BaseUCom.bool_to_matrix b) * pad_u dim k σx
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two])
  show BaseUCom.proj k dim (!b) * _ * BaseUCom.proj k dim (!b) = _
  calc BaseUCom.proj k dim (!b) * (pad_u dim k σx * σ * pad_u dim k σx)
          * BaseUCom.proj k dim (!b)
      = (BaseUCom.proj k dim (!b) * pad_u dim k σx) * σ
          * (pad_u dim k σx * BaseUCom.proj k dim (!b)) := by simp only [Matrix.mul_assoc]
    _ = (pad_u dim k σx * BaseUCom.proj k dim b) * σ
          * (BaseUCom.proj k dim b * pad_u dim k σx) := by rw [hx1, hx2]
    _ = pad_u dim k σx * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b)
          * pad_u dim k σx := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

/-- ★ `suppAt_flip` with the Boolean already evaluated.  ⚠ NOT DECORATION: when the caller's
expected type is `SuppAt k true …`, elaborating `suppAt_flip` unifies `!?b =?= true` BEFORE `?b` is
known, gets stuck, and falls through to unfolding `proj`/`pad_u` to the matrix entries — a 200k
heartbeat timeout on a one-line fact.  Stating `false ↦ true` and `true ↦ false` separately keeps
the unifier on the surface. -/
theorem suppAt_flip_ft {dim k : Nat} {σ : DensityMat dim} (hk : k < dim)
    (h : SuppAt dim k false σ) :
    SuppAt dim k true (pad_u dim k σx * σ * pad_u dim k σx) :=
  suppAt_flip (b := false) hk h

theorem suppAt_flip_tf {dim k : Nat} {σ : DensityMat dim} (hk : k < dim)
    (h : SuppAt dim k true σ) :
    SuppAt dim k false (pad_u dim k σx * σ * pad_u dim k σx) :=
  suppAt_flip (b := true) hk h

/-! ## §4 ★★★★★★ THE `mz` CHANNEL — the branch collapse, once

★ THE TWO GATE DENOTATIONS, so the theorem is about the REAL constructors and not about matrices
that happen to look like them. -/

theorem uc_eval_X_eq (dim q : Nat) : uc_eval (BaseUCom.X q : BaseUCom dim) = pad_u dim q σx := by
  show pad_u dim q (rotation Real.pi 0 Real.pi) = _
  rw [rotation_X]

theorem uc_eval_CNOT_eq (dim q a : Nat) :
    uc_eval (BaseUCom.CNOT q a : BaseUCom dim) = ueval_cnot dim q a := rfl

/-- ★ `CNOT` is Hermitian: its two summands are, and the second's factors commute. -/
theorem cnot_conjTranspose (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a) :
    (ueval_cnot dim q a)ᴴ = ueval_cnot dim q a := by
  show (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, pad_u_conjTranspose,
      pad_u_conjTranspose, pad_u_conjTranspose,
      show (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply],
      show (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply],
      show (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply],
      pad_u_disjoint_comm dim a q σx proj1 ha hq (Ne.symm hqa)]
  rfl

/-- ★ `CNOT(q,a)` commutes with the CONTROL's projector — both are diagonal at `q`. -/
theorem projq_self_comm (dim q : Nat) (b : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : BaseUCom.bool_to_matrix b * M = M * BaseUCom.bool_to_matrix b) :
    pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim q M
      = pad_u dim q M * pad_u dim q (BaseUCom.bool_to_matrix b) := by
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u, hM]

/-- ★ `CNOT(q,a)` commutes with the CONTROL's projector — both are diagonal at `q`. -/
theorem cnot_comm_projControl (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a)
    (b : Bool) :
    ueval_cnot dim q a * BaseUCom.proj q dim b = BaseUCom.proj q dim b * ueval_cnot dim q a := by
  have hd : pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim a σx
      = pad_u dim a σx * pad_u dim q (BaseUCom.bool_to_matrix b) :=
    pad_u_disjoint_comm dim q a _ _ hq ha hqa
  have h0 : pad_u dim q proj0 * pad_u dim q (BaseUCom.bool_to_matrix b)
      = pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim q proj0 := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two])
  have h1 : pad_u dim q proj1 * pad_u dim q (BaseUCom.bool_to_matrix b)
      = pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim q proj1 := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two])
  show (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)
        * pad_u dim q (BaseUCom.bool_to_matrix b)
      = pad_u dim q (BaseUCom.bool_to_matrix b)
        * (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)
  rw [Matrix.add_mul, Matrix.mul_add, h0]
  congr 1
  calc pad_u dim q proj1 * pad_u dim a σx * pad_u dim q (BaseUCom.bool_to_matrix b)
      = pad_u dim q proj1 * (pad_u dim a σx * pad_u dim q (BaseUCom.bool_to_matrix b)) := by
        rw [Matrix.mul_assoc]
    _ = pad_u dim q proj1 * (pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim a σx) := by
        rw [← hd]
    _ = (pad_u dim q proj1 * pad_u dim q (BaseUCom.bool_to_matrix b)) * pad_u dim a σx := by
        rw [Matrix.mul_assoc]
    _ = (pad_u dim q (BaseUCom.bool_to_matrix b) * pad_u dim q proj1) * pad_u dim a σx := by
        rw [h1]
    _ = _ := by rw [Matrix.mul_assoc]

/-- ★ `A·(P·A + Q·B) = P·A` — the correlated projector, squeezed on one side. -/
theorem squeeze_left {R : Type} [Ring R] (P Q A B : R)
    (hAA : A * A = A) (hAB : A * B = 0) (hPA : A * P = P * A) (hQA : A * Q = Q * A) :
    A * (P * A + Q * B) = P * A := by
  calc A * (P * A + Q * B) = (A * P) * A + (A * Q) * B := by noncomm_ring
    _ = (P * A) * A + (Q * A) * B := by rw [hPA, hQA]
    _ = P * (A * A) + Q * (A * B) := by noncomm_ring
    _ = P * A + Q * (0 : R) := by rw [hAA, hAB]
    _ = P * A := by noncomm_ring

/-- ★ …and on the other, which needs no commutation at all. -/
theorem squeeze_right {R : Type} [Ring R] (P Q A B : R)
    (hAA : A * A = A) (hBA : B * A = 0) :
    (P * A + Q * B) * A = P * A := by
  calc (P * A + Q * B) * A = P * (A * A) + Q * (B * A) := by noncomm_ring
    _ = P * A + Q * (0 : R) := by rw [hAA, hBA]
    _ = P * A := by noncomm_ring

/-- ★★★★★★ **THE SPLIT.**  A state in the correlated subspace, squeezed at `a`, lands at the SAME
value on `q`.  ⚠ This is where the ancilla's outcome becomes the DATA's value — the one step that
makes the gadget a measurement of `q` rather than of `a`. -/
theorem corr_split (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a)
    (τ : DensityMat dim) (h : Corr dim q a * τ * Corr dim q a = τ) (b : Bool) :
    SuppAt dim q b (BaseUCom.proj a dim b * τ * BaseUCom.proj a dim b) := by
  have hcomm : ∀ (x y : Bool),
      BaseUCom.proj a dim x * BaseUCom.proj q dim y
        = BaseUCom.proj q dim y * BaseUCom.proj a dim x :=
    fun x y => pad_u_disjoint_comm dim a q _ _ ha hq (Ne.symm hqa)
  have hCsym : Corr dim q a
      = BaseUCom.proj q dim b * BaseUCom.proj a dim b
        + BaseUCom.proj q dim (!b) * BaseUCom.proj a dim (!b) := by
    cases b
    · rfl
    · exact add_comm _ _
  have hPC : BaseUCom.proj a dim b * Corr dim q a
      = BaseUCom.proj q dim b * BaseUCom.proj a dim b := by
    rw [hCsym]
    exact squeeze_left _ _ _ _ (proj_mul_proj_self dim a b)
      (by
        cases b
        · exact proj_mul_proj_ne dim a true
        · exact proj_mul_proj_ne dim a false)
      (hcomm b b) (hcomm b (!b))
  have hCP : Corr dim q a * BaseUCom.proj a dim b
      = BaseUCom.proj q dim b * BaseUCom.proj a dim b := by
    rw [hCsym]
    -- ★ `B * A = 0` is `proj_mul_proj_ne` on the nose — no `cases` needed here, unlike `hPC`,
    --   where the factors are the other way round and `!!b = b` gets in the way.
    exact squeeze_right _ _ _ _ (proj_mul_proj_self dim a b) (proj_mul_proj_ne dim a b)
  show BaseUCom.proj q dim b * _ * BaseUCom.proj q dim b = _
  conv_rhs => rw [← h]
  calc BaseUCom.proj q dim b * (BaseUCom.proj a dim b * τ * BaseUCom.proj a dim b)
          * BaseUCom.proj q dim b
      = (BaseUCom.proj q dim b * BaseUCom.proj a dim b) * τ
          * (BaseUCom.proj q dim b * BaseUCom.proj a dim b) := by
        simp only [Matrix.mul_assoc]
        rw [hcomm b b]
    _ = (BaseUCom.proj a dim b * Corr dim q a) * τ * (Corr dim q a * BaseUCom.proj a dim b) := by
        rw [hPC, hCP]
    _ = BaseUCom.proj a dim b * (Corr dim q a * τ * Corr dim q a)
          * BaseUCom.proj a dim b := by simp only [Matrix.mul_assoc]

/-! ## §5 ★★★★★ THE ASSEMBLY — and the `c_eval` UNFOLDING DISCIPLINE that lets it elaborate

⚠ THE FIRST ATTEMPT WAS WITHDRAWN: chaining §§1–4 through a `show`/`rfl` that unfolds `c_eval` over
the four-level `Com` exhausted an 800k-heartbeat budget, whether the abbreviations were `set`
bindings or raw terms.  The cause was elaboration, not mathematics: `c_eval (embedU (X q))` whnf's
through `uc_eval` to `rotation π 0 π`, and the kernel then compares transcendental matrix entries.

★ THE DISCIPLINE, stated once and obeyed below:
  1. `c_eval` is unfolded ONLY by the constructor-shaped rewrites `c_eval_useq`/`c_eval_skip`
     (`simp only`) and the leaf rewrites `c_eval_cnot`/`c_eval_meas_X` (`rw`).  NEVER by `show`,
     `rfl`, `unfold c_eval`, or `simp [c_eval]`.
  2. Every leaf rewrite carries its Hermiticity already discharged (`Lᴴ = L`, `X_kᴴ = X_k`,
     `P_bᴴ = P_b`), so no intermediate is ever the wrong shape (`L σ L` against `L σ Lᴴ`).
  3. Intermediate states are never named: each step is a lemma over a VARIABLE state with a
     support hypothesis, and the composite (§6) is one `exact` chain.  No `set`, so no `rfl` under
     one.

★★ THE INVARIANT THE MIDDLE OF THE GADGET CARRIES IS `Copies` — "the record wire `c` is a classical
copy of `q`".  It IS the branch collapse: two summands, each with its support pinned, and NOTHING
about their amplitudes.  A caller that wants the weights reads the `outcomes` lane, not this. -/

/-- ★ `c_eval` of a bare gate — a REWRITE, so callers never force `uc_eval` to whnf. -/
theorem c_eval_embedU_eq {dim : Nat} (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU U) ρ = uc_eval U * ρ * (uc_eval U)ᴴ := rfl

/-- ★ `c_eval` of a conditional gate, with the projectors' Hermiticity already discharged.
⚠ USE AS A REWRITE, NEVER AS A `show`: forcing this shape by defeq drags `uc_eval (X q)` down to
`rotation π 0 π` and the elaborator spends its whole budget on transcendentals. -/
theorem c_eval_meas_embedU {dim : Nat} (n : Nat) (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.meas n (Com.embedU U) Com.cskip) ρ
      = uc_eval U * (BaseUCom.proj n dim true * ρ * BaseUCom.proj n dim true) * (uc_eval U)ᴴ
        + BaseUCom.proj n dim false * ρ * BaseUCom.proj n dim false := by
  show uc_eval U * (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ) * (uc_eval U)ᴴ
      + BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ = _
  rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]

/-- ★★★★★ **THE BRANCH RULE.**  A `Com.meas` lands in `|b⟩_k` if both continuations do.
★ THIS IS WHERE THE BRANCH SUM WOULD BE COLLAPSED — once, for the whole gadget. -/
theorem suppAt_meas {dim k n : Nat} {b : Bool} (A B : BaseCom dim) (ρ : DensityMat dim)
    (hA : SuppAt dim k b (c_eval A (BaseUCom.proj n dim true * ρ * BaseUCom.proj n dim true)))
    (hB : SuppAt dim k b (c_eval B (BaseUCom.proj n dim false * ρ * BaseUCom.proj n dim false))) :
    SuppAt dim k b (c_eval (Com.meas n A B) ρ) := by
  show SuppAt dim k b
    (c_eval A (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
      + c_eval B (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
  rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  exact suppAt_add hA hB


/-! ### §5a  Leaf rewrites — Hermiticity discharged -/

theorem σx_conjTranspose : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]

/-- ★ `c_eval` of the rung, as `L σ L`. -/
theorem c_eval_cnot (dim q a : Nat) (hq : q < dim) (ha : a < dim) (hqa : q ≠ a)
    (σ : DensityMat dim) :
    c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) σ
      = ueval_cnot dim q a * σ * ueval_cnot dim q a := by
  rw [c_eval_embedU_eq, uc_eval_CNOT_eq, cnot_conjTranspose dim q a hq ha hqa]

/-- ★ `c_eval` of `meas n (X k) skip`: the `1` branch is corrected by `X_k`, the `0` branch is
squeezed and passed through. -/
theorem c_eval_meas_X (dim n k : Nat) (ρ : DensityMat dim) :
    c_eval (Com.meas n (Com.embedU (BaseUCom.X k)) Com.cskip : BaseCom dim) ρ
      = pad_u dim k σx * (BaseUCom.proj n dim true * ρ * BaseUCom.proj n dim true)
          * pad_u dim k σx
        + BaseUCom.proj n dim false * ρ * BaseUCom.proj n dim false := by
  rw [c_eval_meas_embedU, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]

/-- ★ The compiler seeds every `frame` fold with `skip`, so a `when` branch is `skip ; X`, never a
bare `X`.  Strip it here, once, by the constructor rewrites. -/
theorem c_eval_meas_skipseq {dim : Nat} (n : Nat) (A B : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.meas n (Com.useq Com.cskip A) B) ρ = c_eval (Com.meas n A B) ρ := by
  simp only [c_eval_meas, c_eval_useq, c_eval_skip]

/-! ### §5b  Support transport, with Hermiticity built in -/

/-- ★ `suppAt_conj` for a HERMITIAN `U`, so the result is `U σ U` — the shape the leaves emit. -/
theorem suppAt_conj_herm {dim k : Nat} {b : Bool} {σ : DensityMat dim} (U : Square dim)
    (hUH : Uᴴ = U) (hU : U * BaseUCom.proj k dim b = BaseUCom.proj k dim b * U)
    (h : SuppAt dim k b σ) : SuppAt dim k b (U * σ * U) := by
  have := suppAt_conj U hU h
  rwa [hUH] at this

/-- ★ A projector on ANOTHER wire leaves support alone. -/
theorem suppAt_proj_other {dim k j : Nat} {b : Bool} (hjk : j ≠ k) (b' : Bool)
    {σ : DensityMat dim} (h : SuppAt dim k b σ) :
    SuppAt dim k b (BaseUCom.proj j dim b' * σ * BaseUCom.proj j dim b') :=
  suppAt_conj_herm _ (BaseUCom.proj_conjTranspose j dim b')
    (pad_u_disjoint_comm' dim j k (BaseUCom.bool_to_matrix b') (BaseUCom.bool_to_matrix b) hjk) h

/-- ★ An `X` on ANOTHER wire leaves support alone. -/
theorem suppAt_X_other {dim k j : Nat} {b : Bool} (hjk : j ≠ k)
    {σ : DensityMat dim} (h : SuppAt dim k b σ) :
    SuppAt dim k b (pad_u dim j σx * σ * pad_u dim j σx) :=
  suppAt_conj_herm _ (by rw [pad_u_conjTranspose, σx_conjTranspose])
    (pad_u_disjoint_comm' dim j k σx (BaseUCom.bool_to_matrix b) hjk) h

/-- ★ `CNOT(q,a)` commutes with a projector on a THIRD wire — the record, once written, is untouched
by the second rung.  ★ Needs only distinctness: `pad_u_disjoint_comm'` is bound-free. -/
theorem cnot_comm_projOther (dim q a c : Nat) (hcq : c ≠ q) (hca : c ≠ a) (b : Bool) :
    ueval_cnot dim q a * BaseUCom.proj c dim b = BaseUCom.proj c dim b * ueval_cnot dim q a := by
  have h0 : pad_u dim q proj0 * pad_u dim c (BaseUCom.bool_to_matrix b)
      = pad_u dim c (BaseUCom.bool_to_matrix b) * pad_u dim q proj0 :=
    pad_u_disjoint_comm' dim q c _ _ (Ne.symm hcq)
  have h1 : pad_u dim q proj1 * pad_u dim a σx * pad_u dim c (BaseUCom.bool_to_matrix b)
      = pad_u dim c (BaseUCom.bool_to_matrix b) * (pad_u dim q proj1 * pad_u dim a σx) := by
    calc pad_u dim q proj1 * pad_u dim a σx * pad_u dim c (BaseUCom.bool_to_matrix b)
        = pad_u dim q proj1 * (pad_u dim a σx * pad_u dim c (BaseUCom.bool_to_matrix b)) := by
          rw [Matrix.mul_assoc]
      _ = pad_u dim q proj1 * (pad_u dim c (BaseUCom.bool_to_matrix b) * pad_u dim a σx) := by
          rw [pad_u_disjoint_comm' dim a c _ _ (Ne.symm hca)]
      _ = (pad_u dim q proj1 * pad_u dim c (BaseUCom.bool_to_matrix b)) * pad_u dim a σx := by
          rw [Matrix.mul_assoc]
      _ = (pad_u dim c (BaseUCom.bool_to_matrix b) * pad_u dim q proj1) * pad_u dim a σx := by
          rw [pad_u_disjoint_comm' dim q c _ _ (Ne.symm hcq)]
      _ = _ := by rw [Matrix.mul_assoc]
  show (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)
        * pad_u dim c (BaseUCom.bool_to_matrix b)
      = pad_u dim c (BaseUCom.bool_to_matrix b)
        * (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim a σx)
  rw [Matrix.add_mul, Matrix.mul_add, h0, h1]

/-! ### §5c  ★★★★★★ THE INVARIANT — `c` IS A CLASSICAL COPY OF `q` -/

/-- **`ρ` splits into a `q=c=1` summand and a `q=c=0` summand.**  ⚠ This is the ENTIRE content of
"the measurement wrote the outcome into `c`": two summands with pinned support, no weights. -/
def Copies (dim q c : Nat) (ρ : DensityMat dim) : Prop :=
  ∃ ρ₁ ρ₀ : DensityMat dim, ρ = ρ₁ + ρ₀
    ∧ SuppAt dim q true ρ₁ ∧ SuppAt dim c true ρ₁
    ∧ SuppAt dim q false ρ₀ ∧ SuppAt dim c false ρ₀

/-- ★★★★★ **THE MEASUREMENT WRITES THE COPY.**  From the correlated subspace (`a = q`) with a clean
`c`, `meas a (X c)` yields a `Copies` state: the `a=1` branch is flipped onto `c=1` and, by
`corr_split`, sits at `q=1`; the `a=0` branch is untouched at `c=0` and sits at `q=0`. -/
theorem copies_of_meas (dim q a c : Nat) (hq : q < dim) (ha : a < dim) (hc : c < dim)
    (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c) (τ : DensityMat dim)
    (hCorr : Corr dim q a * τ * Corr dim q a = τ) (hτc : SuppAt dim c false τ) :
    Copies dim q c
      (c_eval (Com.meas a (Com.embedU (BaseUCom.X c)) Com.cskip : BaseCom dim) τ) := by
  rw [c_eval_meas_X]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · exact suppAt_X_other (Ne.symm hqc) (corr_split dim q a hq ha hqa τ hCorr true)
  · exact suppAt_flip_ft hc (suppAt_proj_other hac true hτc)
  · exact corr_split dim q a hq ha hqa τ hCorr false
  · exact suppAt_proj_other hac false hτc

/-- ★★★ **THE SECOND RUNG KEEPS THE COPY** — `L` commutes with `P^q` (its control) and with `P^c`
(a third wire), so both summands keep their support. -/
theorem copies_cnot (dim q a c : Nat) (hq : q < dim) (ha : a < dim)
    (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c) {ρ : DensityMat dim} (h : Copies dim q c ρ) :
    Copies dim q c (c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) ρ) := by
  obtain ⟨ρ₁, ρ₀, rfl, h1q, h1c, h0q, h0c⟩ := h
  rw [c_eval_cnot dim q a hq ha hqa]
  have hH := cnot_conjTranspose dim q a hq ha hqa
  refine ⟨ueval_cnot dim q a * ρ₁ * ueval_cnot dim q a,
          ueval_cnot dim q a * ρ₀ * ueval_cnot dim q a,
          by rw [Matrix.mul_add, Matrix.add_mul], ?_, ?_, ?_, ?_⟩
  · exact suppAt_conj_herm _ hH (cnot_comm_projControl dim q a hq ha hqa true) h1q
  · exact suppAt_conj_herm _ hH
      (cnot_comm_projOther dim q a c (Ne.symm hqc) (Ne.symm hac) true) h1c
  · exact suppAt_conj_herm _ hH (cnot_comm_projControl dim q a hq ha hqa false) h0q
  · exact suppAt_conj_herm _ hH
      (cnot_comm_projOther dim q a c (Ne.symm hqc) (Ne.symm hac) false) h0c

/-- ★★★★★ **THE CORRECTION.**  On a `Copies` state, `meas c (X q)` fires `X_q` on exactly the `q=1`
summand (`P^c_1` annihilates the other) and passes the `q=0` summand through — both land at
`|0⟩_q`.  ★ THIS is where the two branches become ONE support statement. -/
theorem suppAt_of_copies (dim q c : Nat) (hq : q < dim) {ρ : DensityMat dim}
    (h : Copies dim q c ρ) :
    SuppAt dim q false
      (c_eval (Com.meas c (Com.useq Com.cskip (Com.embedU (BaseUCom.X q))) Com.cskip
        : BaseCom dim) ρ) := by
  obtain ⟨ρ₁, ρ₀, rfl, h1q, h1c, h0q, h0c⟩ := h
  rw [c_eval_meas_skipseq, c_eval_meas_X]
  have hk1 := suppAt_kill_ft h0c
  have hk0 := suppAt_kill_tf h1c
  have hs1 : BaseUCom.proj c dim true * (ρ₁ + ρ₀) * BaseUCom.proj c dim true = ρ₁ := by
    rw [Matrix.mul_add, Matrix.add_mul, suppAt_keep h1c, hk1, add_zero]
  have hs0 : BaseUCom.proj c dim false * (ρ₁ + ρ₀) * BaseUCom.proj c dim false = ρ₀ := by
    rw [Matrix.mul_add, Matrix.add_mul, hk0, suppAt_keep h0c, zero_add]
  rw [hs1, hs0]
  exact suppAt_add (suppAt_flip_tf hq h1q) h0q

/-! ## §6 ★★★★★★ THE COMPOSITE — `mz` LANDS IN `|0⟩_q` -/

/-- **THE COMPILED `mz` BODY**, exactly as `allocCircAt` + `Circ.toBaseCom` emit it — every `skip`
the folds seed is KEPT, because the theorem is about the artifact's lowering, not a tidy twin.
`q` = the data wire, `a` = `measAnc`, `c` = the record wire.
★ PINNED to the compiler: `Examples/Primer/MzPPMSpecSat.mz_lowers` proves
`ppmDenote genv 8 aenv dim ab mb ma env mzBodyP = some (mzComC dim q0 (ma.eval …) cb)` for the
PARSED gadget body of `01_primer.qppm`/`10_DJ.qppm`, so this is the artifact's lowering and not a
twin.
⚠ Distinct from `Ex3_MeasUncompute.mzCom`, which is the `.prog` rail's `measure; reset` and has no
ancilla or record. -/
noncomputable def mzComC (dim q a c : Nat) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.useq Com.cskip Com.cskip)
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT q a)))
        (Com.useq (Com.meas a (Com.embedU (BaseUCom.X c)) Com.cskip)
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT q a)))
            (Com.useq Com.cskip Com.cskip)))))
    (Com.meas c (Com.useq Com.cskip (Com.embedU (BaseUCom.X q))) Com.cskip)

/-- ★★★★★★ **`mz` LANDS IN `|0⟩_q`** — the header's table, as one `exact` chain over §5's lemmas.
⚠ `a` AND `c` MUST START CLEAN; the spec language supplies that (an `assumes` pins every unnamed
wire to `|0⟩`), and the `ppmSpecSat` row discharges it from the `assumes` rather than assuming it.
★ The proof never unfolds `c_eval` by defeq — `simp only` with the two constructor rewrites, then
the chain.  It elaborates in well under a second where the `show`/`rfl` route exhausted 800k. -/
theorem mz_lands_in_zero (dim q a c : Nat) (hq : q < dim) (ha : a < dim) (hc : c < dim)
    (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c) (σ : DensityMat dim)
    (hσa : SuppAt dim a false σ) (hσc : SuppAt dim c false σ) :
    SuppAt dim q false (c_eval (mzComC dim q a c) σ) := by
  unfold mzComC
  simp only [c_eval_useq, c_eval_skip]
  have hL : (ueval_cnot dim q a)ᴴ = ueval_cnot dim q a := cnot_conjTranspose dim q a hq ha hqa
  -- rung 1: clean at `a` ⇒ correlated; clean at `c` stays clean at `c`
  have hCorr : Corr dim q a * c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) σ
        * Corr dim q a
      = c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) σ := by
    rw [c_eval_cnot dim q a hq ha hqa]
    exact corr_of_cleanAt dim q a hq ha hqa σ hσa
  have hc1 : SuppAt dim c false (c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) σ) := by
    rw [c_eval_cnot dim q a hq ha hqa]
    exact suppAt_conj_herm _ hL (cnot_comm_projOther dim q a c (Ne.symm hqc) (Ne.symm hac) false)
      hσc
  exact suppAt_of_copies dim q c hq
    (copies_cnot dim q a c hq ha hqa hqc hac
      (copies_of_meas dim q a c hq ha hc hqa hqc hac _ hCorr hc1))

end FormalRV.QParamPPM.MeasureResetCore
