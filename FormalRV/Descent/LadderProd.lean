import Mathlib.Analysis.CStarAlgebra.Matrix
import FormalRV.QFT.AQFTCompile
import FormalRV.QPE.ControlledGates
import FormalRV.Descent.ApproxError
import FormalRV.Verifier.ProofGate

/-!
  # `FormalRV.Descent.LadderProd` — gaps (C2) and (C3) of the AQFT error chain

  `FormalRV/Descent/ApproxError.lean` proved the TELESCOPING step (`prod_dist_le`): replacing
  factors inside a product of norm-≤-1 matrices moves the product by at most the sum of the
  per-factor moves.  To USE it on the actual compiler output
  (`FormalRV.Framework.AQFTCompile.compileLadder`) three things were missing:

  * **(C1)** each factor has `‖·‖ ≤ 1`;
  * **(C2)** `uc_eval (compileLadder c rs)` written as a `List.prod`;
  * **(C3)** the per-gate drop bound `‖uc_eval (controlled_Rz q t λ) − 1‖ ≤ |λ|` at the FULL
    dimension `2^dim` (not the `2 × 2` toy version already in `ApproxError`).

  This file closes all three, **for the gates that actually occur in `compileLadder`**, and
  assembles them into a circuit-level bound on the compiled ladder.

  ## Route

  (C3) is the one with content.  `controlled_Rz` is a controlled PHASE, hence diagonal in the
  computational basis.  The repo already proves its basis-vector action
  (`FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct` : it scales `f_to_vec dim f` by
  `if f q ∧ f t then e^{iλ} else 1`).  Combining that with the big-endian decoder
  `basis_vector_eq_f_to_vec_nat` and `matrix_eq_of_basis_action` turns the action statement into
  an honest matrix identity `uc_eval (controlled_Rz q t λ) = Matrix.diagonal (crzDiag …)`.
  From there `Matrix.l2_opNorm_diagonal` reduces every operator-norm question about the gate to a
  sup over its (explicit) diagonal entries, and `ApproxQFT.dropRotationError_le` finishes.

  The SAME diagonal form gives (C1) for free: the entries are unimodular, so `‖·‖ = 1`.

  ## Endianness

  `funbool_to_nat` is documented BIG-ENDIAN (`Core/QuantumLib.lean:27` — `f 0` is the
  most-significant bit) and `nat_to_funbool n j i = (j / 2^(n-1-i)) % 2 = 1` is its inverse.
  `crzDiag` is stated in terms of `nat_to_funbool`, so it inherits exactly that convention; no
  independent bit-order choice is made here.

  ## Numerical validation

  Genuinely impossible for these objects: `uc_eval` is `noncomputable` (it goes through
  `Complex.exp` and `Matrix.reindex`), so `#eval`/`#guard` cannot touch it.  In place of numeric
  spot-checks the file carries SYMBOLIC spot-checks (`ladder_prod_spot_check_*`) that pin the
  (C2) orientation on 0-, 1- and 2-element ladders — the thing a numeric check would have caught.
-/

namespace FormalRV.Descent.LadderProd

open FormalRV.Framework
open FormalRV.Framework.AQFTCompile
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

/-! ## §0. Diagonal-matrix norm toolkit.

Two small facts about the L2 operator norm of a diagonal matrix.  `ApproxError` has the `2 × 2`
special cases (`norm_diag_zero_right`); these are the `Fin n` versions, which is what a
`dim`-qubit gate needs. -/

/-- Operator-norm bound for a diagonal matrix from a bound on its entries. -/
theorem norm_diagonal_le_of_entries {n : ℕ} (d : Fin n → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j, ‖d j‖ ≤ B) :
    ‖(Matrix.diagonal d : Matrix (Fin n) (Fin n) ℂ)‖ ≤ B := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hB).2 h

/-- **The identity has operator norm at most one** — the `hone` side condition that every lemma
in `FormalRV.Descent.Approx` carries.  Discharged once and for all here. -/
theorem norm_one_le_one {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one]
  refine norm_diagonal_le_of_entries _ 1 zero_le_one ?_
  intro j; simp

/-- Operator-norm bound for `diagonal d − 1`, from a bound on `‖d j − 1‖`. -/
theorem norm_diagonal_sub_one_le {n : ℕ} (d : Fin n → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j, ‖d j - 1‖ ≤ B) :
    ‖(Matrix.diagonal d : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ B := by
  have hsub : (Matrix.diagonal d : Matrix (Fin n) (Fin n) ℂ) - 1 = Matrix.diagonal (d - 1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rfl
  rw [hsub]
  refine norm_diagonal_le_of_entries _ B hB ?_
  intro j
  simpa using h j

/-- A diagonal matrix acting on a basis vector is that basis vector scaled by the corresponding
diagonal entry.  (The `basis_vector` counterpart of `Matrix.diagonal_mulVec_single`, in the
repo's own `Matrix (Fin n) (Fin 1) ℂ` column-vector encoding.) -/
theorem diagonal_mul_basis_vector {n : ℕ} (d : Fin n → ℂ) (k : Fin n) :
    (Matrix.diagonal d) * basis_vector n k.val = d k • basis_vector n k.val := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [mul_basis_vector_apply (Matrix.diagonal d) k.val k.isLt i]
  by_cases h : i = k
  · subst h
    simp [Matrix.diagonal_apply_eq, basis_vector]
  · have hne : i ≠ (⟨k.val, k.isLt⟩ : Fin n) := by simpa using h
    have hne' : i.val ≠ k.val := fun hc => h (Fin.ext hc)
    rw [Matrix.diagonal_apply_ne d hne]
    simp [basis_vector, hne']

/-! ## §1. (C3) — `controlled_Rz` in explicit DIAGONAL form at dimension `2^dim`. -/

/-- The diagonal of `controlled_Rz q t λ` at dimension `2^dim`: the basis index `j` picks up the
phase `e^{iλ}` exactly when bits `q` and `t` of `j` are both set (bit positions read through the
repo's big-endian `nat_to_funbool`). -/
noncomputable def crzDiag (dim q t : ℕ) (lam : ℝ) : Fin (2 ^ dim) → ℂ :=
  fun j =>
    if nat_to_funbool dim j.val q ∧ nat_to_funbool dim j.val t then
      Complex.exp ((lam : ℂ) * Complex.I)
    else 1

/-- **★ (C3a) `controlled_Rz` IS DIAGONAL.**  The five-gate decomposition
`Rz(λ/2) q ; CNOT q t ; Rz(−λ/2) t ; CNOT q t ; Rz(λ/2) t` has, at dimension `2^dim`, the matrix
semantics `Matrix.diagonal (crzDiag dim q t λ)`.

This upgrades the repo's existing basis-VECTOR action theorem
(`SQIRPort.controlled_Rz_acts_on_basis_correct`) into a matrix identity, which is what any
operator-norm argument needs.  Proof: agree on every basis column, using the big-endian decoder
`basis_vector_eq_f_to_vec_nat` to move between `basis_vector` and `f_to_vec`. -/
theorem uc_eval_controlled_Rz_diagonal {dim : ℕ} (q t : ℕ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    (uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim) : Square dim)
      = Matrix.diagonal (crzDiag dim q t lam) := by
  apply matrix_eq_of_basis_action
  intro k
  rw [diagonal_mul_basis_vector, basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  rw [show (BaseUCom.controlled_Rz q t lam : BaseUCom dim)
        = FormalRV.SQIRPort.controlled_Rz q t lam from rfl]
  rw [FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam _]
  rfl

/-- **★★ (C3) THE PER-GATE DROP BOUND AT FULL DIMENSION.**

    `‖uc_eval (controlled_Rz q t λ : BaseUCom dim) − 1‖ ≤ |λ|`

in the L2 operator norm on `2^dim × 2^dim` matrices.  This is the `dim`-qubit analogue of the
already-proved `2 × 2` `FormalRV.Descent.Approx.rotationMat_sub_one_norm_le`, and it is the shape
the telescoping lemma `Approx.prod_dist_le` consumes.

Proof: the gate is `Matrix.diagonal (crzDiag …)` (§1), so `gate − 1` is diagonal with every entry
either `0` or `e^{iλ} − 1`; `Matrix.l2_opNorm_diagonal` reduces the operator norm to the sup of
those, and the repo's own chord-≤-arc bound `ApproxQFT.dropRotationError_le` bounds it by `|λ|`. -/
theorem norm_uc_eval_controlled_Rz_sub_one {dim : ℕ} (q t : ℕ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    ‖(uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim) : Square dim) - 1‖ ≤ |lam| := by
  rw [uc_eval_controlled_Rz_diagonal q t hq ht hqt lam]
  refine norm_diagonal_sub_one_le _ _ (abs_nonneg lam) ?_
  intro j
  unfold crzDiag
  by_cases h : nat_to_funbool dim j.val q ∧ nat_to_funbool dim j.val t
  · rw [if_pos h]
    exact FormalRV.Framework.ApproxQFT.dropRotationError_le lam
  · rw [if_neg h]
    simp [abs_nonneg lam]

/-- **(C1) for the ladder's gates.**  `controlled_Rz` is diagonal with UNIMODULAR entries, hence
has operator norm at most one.  This discharges — for exactly the gates `compileLadder` emits —
the `hU`/`hV` side conditions of `Approx.prod_dist_le`, with no appeal to a general
"well-typed ⟹ unitary ⟹ ‖·‖ ≤ 1" chain. -/
theorem norm_uc_eval_controlled_Rz_le_one {dim : ℕ} (q t : ℕ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    ‖(uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim) : Square dim)‖ ≤ 1 := by
  rw [uc_eval_controlled_Rz_diagonal q t hq ht hqt lam]
  refine norm_diagonal_le_of_entries _ 1 zero_le_one ?_
  intro j
  unfold crzDiag
  by_cases h : nat_to_funbool dim j.val q ∧ nat_to_funbool dim j.val t
  · rw [if_pos h, Complex.norm_exp]
    simp
  · rw [if_neg h]; simp

/-! ## §2. (C2) — the compiled ladder as a `List.prod`.

`uc_eval (UCom.seq a b) = uc_eval b * uc_eval a` (SQIR's right-to-left convention; verified by
`rfl` below, NOT assumed), and `compileLadder c rs = rs.foldr (seq ∘ compileRot c) SKIP`.  So the
ladder's matrix is the product of the per-rotation matrices in REVERSED list order. -/

/-- SQIR sequencing is right-to-left matrix multiplication.  Stated (and proved by `rfl`) so the
orientation of everything below is on the record rather than assumed. -/
theorem uc_eval_seq {dim : ℕ} (a b : BaseUCom dim) :
    (uc_eval (UCom.seq a b) : Square dim) = uc_eval b * uc_eval a := rfl

/-- **★ (C2) THE LADDER IS A PRODUCT.**  The compiled cutoff-`c` ladder's matrix semantics is the
`List.prod` of its per-rotation matrices, taken over the REVERSED rotation list (SQIR sequences
left-to-right, matrices compose right-to-left).

Requires `0 < dim` only because the ladder's `SKIP` terminator is `ID 0`, whose semantics is the
zero matrix when `dim = 0`. -/
theorem uc_eval_compileLadder_prod {dim : ℕ} (hd : 0 < dim) (c : ℕ) (rs : List PhaseRot) :
    (uc_eval (compileLadder c rs : BaseUCom dim) : Square dim)
      = (rs.reverse.map (fun r => (uc_eval (compileRot c r : BaseUCom dim) : Square dim))).prod := by
  induction rs with
  | nil =>
      show (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = _
      rw [uc_eval_SKIP_eq_one hd]
      simp
  | cons r rs ih =>
      show (uc_eval (UCom.seq (compileRot c r) (compileLadder c rs)) : Square dim) = _
      rw [uc_eval_seq, ih]
      simp [List.reverse_cons, List.map_append, List.prod_append]

/-- Equivalent phrasing of (C2) with the `reverse` on the outside — the form stated in the task
description.  `List.map_reverse` relates the two. -/
theorem uc_eval_compileLadder_prod' {dim : ℕ} (hd : 0 < dim) (c : ℕ) (rs : List PhaseRot) :
    (uc_eval (compileLadder c rs : BaseUCom dim) : Square dim)
      = ((rs.map (fun r => (uc_eval (compileRot c r : BaseUCom dim) : Square dim))).reverse).prod := by
  rw [uc_eval_compileLadder_prod hd c rs, List.map_reverse]

/-! ### Symbolic spot-checks pinning the (C2) orientation.

`uc_eval` is `noncomputable`, so `#eval`/`#guard` are unavailable; these `example`s are the
executable-in-spirit substitute.  They pin the ORDER — the thing a numeric check would catch. -/

example {dim : ℕ} (hd : 0 < dim) (c : ℕ) :
    (uc_eval (compileLadder c ([] : List PhaseRot) : BaseUCom dim) : Square dim) = 1 := by
  rw [uc_eval_compileLadder_prod hd c []]; simp

example {dim : ℕ} (hd : 0 < dim) (c : ℕ) (r : PhaseRot) :
    (uc_eval (compileLadder c [r] : BaseUCom dim) : Square dim)
      = uc_eval (compileRot c r : BaseUCom dim) := by
  rw [uc_eval_compileLadder_prod hd c [r]]; simp

/-- Two-element case: the SECOND rotation of the list multiplies on the LEFT. -/
example {dim : ℕ} (hd : 0 < dim) (c : ℕ) (r₀ r₁ : PhaseRot) :
    (uc_eval (compileLadder c [r₀, r₁] : BaseUCom dim) : Square dim)
      = uc_eval (compileRot c r₁ : BaseUCom dim) * uc_eval (compileRot c r₀ : BaseUCom dim) := by
  rw [uc_eval_compileLadder_prod hd c [r₀, r₁]]
  simp

/-! ## §3. Per-position bounds for the compiler, and the assembled circuit bound. -/

/-- `compileRot` emits a norm-≤-1 matrix: either a `controlled_Rz` (§1) or `SKIP` (the identity).
The `hwt` side condition is only consumed in the first branch. -/
theorem norm_uc_eval_compileRot_le_one {dim : ℕ} (hd : 0 < dim) (c : ℕ) (r : PhaseRot)
    (hwt : r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t) :
    ‖(uc_eval (compileRot c r : BaseUCom dim) : Square dim)‖ ≤ 1 := by
  unfold compileRot
  by_cases h : r.m < c
  · rw [if_pos h]
    exact norm_uc_eval_controlled_Rz_le_one r.q r.t hwt.1 hwt.2.1 hwt.2.2 _
  · rw [if_neg h, uc_eval_SKIP_eq_one hd]
    exact norm_one_le_one

/-- **★ THE PER-POSITION COMPILER ERROR.**  At depth `m`, the cutoff-`c` compiler either KEEPS the
rotation (`m < c`, zero error) or DROPS it (`m ≥ c`, error at most `π/2^m`).  Exactly the summand
that `ApproxQFT.aqft_ladder_error_budget` sums.

Note the "exact" gate is written `compileRot c' r` for any cutoff `c'` above the depth — no new
definition of "the exact ladder" is introduced; `compileLadder c' rs` with `∀ r ∈ rs, r.m < c'`
IS the exact ladder. -/
theorem norm_uc_eval_compileRot_sub_le {dim : ℕ} (hd : 0 < dim) (c c' : ℕ) (r : PhaseRot)
    (hwt : r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t) (hc' : r.m < c') :
    ‖(uc_eval (compileRot c' r : BaseUCom dim) : Square dim)
        - uc_eval (compileRot c r : BaseUCom dim)‖
      ≤ (if r.m < c then 0 else Real.pi / 2 ^ r.m) := by
  unfold compileRot
  rw [if_pos hc']
  by_cases h : r.m < c
  · rw [if_pos h, if_pos h, sub_self, norm_zero]
  · rw [if_neg h, if_neg h, uc_eval_SKIP_eq_one hd]
    have hb := norm_uc_eval_controlled_Rz_sub_one (dim := dim) r.q r.t hwt.1 hwt.2.1 hwt.2.2
      (-(Real.pi / 2 ^ r.m))
    rwa [abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi / 2 ^ r.m)] at hb

/-- **★★★ THE ASSEMBLED CIRCUIT-LEVEL BOUND.**  The cutoff-`c` compiled ladder differs from the
exact ladder (= the cutoff-`c'` ladder, for any `c'` above every depth in `rs`) by at most the sum
of the DROPPED rotations' angles.

This is (C1)+(C2)+(C3) plugged into `FormalRV.Descent.Approx.prod_dist_le`.  Every hypothesis is
structural (`0 < dim`, each rotation acts on two distinct in-range wires, `c'` above every depth);
none is an assumed norm bound. -/
theorem compileLadder_drop_error_le {dim : ℕ} (hd : 0 < dim) (c c' : ℕ) (rs : List PhaseRot)
    (hwt : ∀ r ∈ rs, r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t)
    (hc' : ∀ r ∈ rs, r.m < c') :
    ‖(uc_eval (compileLadder c' rs : BaseUCom dim) : Square dim)
        - uc_eval (compileLadder c rs : BaseUCom dim)‖
      ≤ (rs.map (fun r => if r.m < c then 0 else Real.pi / 2 ^ r.m)).sum := by
  rw [uc_eval_compileLadder_prod hd c' rs, uc_eval_compileLadder_prod hd c rs]
  set g' : PhaseRot → Square dim := fun r => uc_eval (compileRot c' r : BaseUCom dim) with hg'
  set g : PhaseRot → Square dim := fun r => uc_eval (compileRot c r : BaseUCom dim) with hg
  have hmemrev : ∀ r ∈ rs.reverse, r ∈ rs := by
    intro r hr; simpa using hr
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le norm_one_le_one _ _ ?_ ?_ ?_) ?_
  · simp
  · intro U hU
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hU
    exact norm_uc_eval_compileRot_le_one hd c' r (hwt r (hmemrev r hr))
  · intro V hV
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hV
    exact norm_uc_eval_compileRot_le_one hd c r (hwt r (hmemrev r hr))
  · -- the zip of two maps over the same list is a map of pairs; then compare termwise
    rw [List.zip_map', List.map_map]
    rw [show ((fun p : Square dim × Square dim => ‖p.1 - p.2‖) ∘ fun r => (g' r, g r))
          = (fun r => ‖g' r - g r‖) from rfl]
    rw [List.map_reverse, List.sum_reverse]
    refine List.sum_le_sum ?_
    intro r hr
    exact norm_uc_eval_compileRot_sub_le hd c c' r (hwt r hr) (hc' r hr)

/-- **★★★ CLAIM C, on the actual compiler output.**  Combining the assembled bound with the
repo's geometric tail `ApproxQFT.aqft_ladder_error_budget`: if the ladder's dropped depths lie in
`[c, n)` and each depth occurs at most once (both packaged as the single hypothesis `hsum`, which
`aqft_ladder_error_budget` then closes), the compiled ladder is within `2π/2^c` of the exact one. -/
theorem compileLadder_error_le_tail {dim : ℕ} (hd : 0 < dim) (c c' n : ℕ) (hcn : c ≤ n)
    (rs : List PhaseRot)
    (hwt : ∀ r ∈ rs, r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t)
    (hc' : ∀ r ∈ rs, r.m < c')
    (hsum : (rs.map (fun r => if r.m < c then 0 else Real.pi / 2 ^ r.m)).sum
              ≤ ∑ m ∈ Finset.Ico c n, (Real.pi / 2 ^ m)) :
    ‖(uc_eval (compileLadder c' rs : BaseUCom dim) : Square dim)
        - uc_eval (compileLadder c rs : BaseUCom dim)‖
      ≤ 2 * Real.pi / 2 ^ c :=
  le_trans (le_trans (compileLadder_drop_error_le hd c c' rs hwt hc') hsum)
    (FormalRV.Framework.ApproxQFT.aqft_ladder_error_budget c n hcn)

/-! ## §4. Non-vacuity.

`#verify_clean` checks axioms, not satisfiability.  The two headline theorems above carry four
hypotheses (`0 < dim`, in-range distinct wires, `c'` above every depth, and the tail comparison);
this exhibits a JOINT witness in which a rotation is genuinely DROPPED, so the bound is not
being proved about an empty hypothesis set or about a ladder where nothing is approximated. -/

/-- Joint witness: `dim = 2`, a two-rotation ladder on wires `0 → 1` at depths `0` and `3`,
exact cutoff `c' = 4`, compiled cutoff `c = 1`.  Depth `3 ≥ 1` is dropped, so the right-hand side
of `compileLadder_drop_error_le` is the strictly positive `π/8`. -/
theorem drop_error_hypotheses_witness :
    (0 : ℕ) < 2 ∧
    (∀ r ∈ [({ q := 0, t := 1, m := 0 } : PhaseRot), { q := 0, t := 1, m := 3 }],
        r.q < 2 ∧ r.t < 2 ∧ r.q ≠ r.t) ∧
    (∀ r ∈ [({ q := 0, t := 1, m := 0 } : PhaseRot), { q := 0, t := 1, m := 3 }],
        r.m < 4) ∧
    ([({ q := 0, t := 1, m := 0 } : PhaseRot), { q := 0, t := 1, m := 3 }].map
        (fun r => if r.m < 1 then 0 else Real.pi / 2 ^ r.m)).sum = Real.pi / 8 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num
  · intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num
  · norm_num

/-! ## Gates. -/

#verify_clean FormalRV.Descent.LadderProd.norm_diagonal_le_of_entries
#verify_clean FormalRV.Descent.LadderProd.norm_one_le_one
#verify_clean FormalRV.Descent.LadderProd.norm_diagonal_sub_one_le
#verify_clean FormalRV.Descent.LadderProd.diagonal_mul_basis_vector
#verify_clean FormalRV.Descent.LadderProd.uc_eval_controlled_Rz_diagonal
#verify_clean FormalRV.Descent.LadderProd.norm_uc_eval_controlled_Rz_sub_one
#verify_clean FormalRV.Descent.LadderProd.norm_uc_eval_controlled_Rz_le_one
#verify_clean FormalRV.Descent.LadderProd.uc_eval_seq
#verify_clean FormalRV.Descent.LadderProd.uc_eval_compileLadder_prod
#verify_clean FormalRV.Descent.LadderProd.uc_eval_compileLadder_prod'
#verify_clean FormalRV.Descent.LadderProd.norm_uc_eval_compileRot_le_one
#verify_clean FormalRV.Descent.LadderProd.norm_uc_eval_compileRot_sub_le
#verify_clean FormalRV.Descent.LadderProd.compileLadder_drop_error_le
#verify_clean FormalRV.Descent.LadderProd.compileLadder_error_le_tail
#verify_clean FormalRV.Descent.LadderProd.drop_error_hypotheses_witness

end FormalRV.Descent.LadderProd
